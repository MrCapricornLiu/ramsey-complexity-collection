module
public import Ramsey.PruneRandom.Tail

/-! # A uniform signed correlation bound for all legal patterns -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.PruneRandom
open Signed Prune
open Guards (mark mark_of mark_not mark_nonneg mark_mono mark_union avg_product)

variable {r n t p : ℕ} {A : Finset (Side r n → ℝ)}

abbrev Request (A : Finset (Side r n → ℝ)) :=
  A × Finset (Edge r) × Finset (Edge r) × Finset (Edge r)

/-- Count even illegal requests. The number of tests is bounded independently
of the number of choices of the three edge sets. -/
theorem requests (s : Prune.Scale r n t p) (ha : A.card ≤ 2^p) :
    Fintype.card (Request A) * 2^(t+1) ≤ 2^(8*p) := by
  have ht : t+1 ≤ p := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_right (by decide) (by omega : t ≤ 10*t)).trans s.entropy)
  have hr : r*r ≤ p := by
    refine (Nat.mul_le_mul s.positions s.positions).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans s.entropy
  simp only [Request,Edge,Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,
    Fintype.card_coe]
  calc
    _ ≤ 2^p * (2^(r*r) * (2^(r*r)*2^(r*r))) * 2^(t+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    _ = 2^(p + (r*r + (r*r + r*r)) + (t+1)) := by simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem family_tail [NeZero n] (s : Prune.Scale r n t p) (ha : A.card ≤ 2^p)
    (hf : ∀ f ∈ A, ∀ X, |f X| ≤ 1) :
    (𝔼 ω : Bits r n, mark (Regular ω t ∧ ¬∀ f ∈ A, Low ω t f)) ≤ (1/2:ℝ)^(t+1) := by
  let E (a : Request A) (ω : Bits r n) := Legal t a.2.1 a.2.2.1 a.2.2.2 ∧
    breach t a.1.val a.2.1 a.2.2.1 a.2.2.2 ω
  have hp (a : Request A) : (𝔼 ω, mark (E a ω)) ≤ (1/2:ℝ)^(8*p) := by
    by_cases h : Legal t a.2.1 a.2.2.1 a.2.2.2
    · simpa only [E,h,true_and] using single_tail s h (hf _ a.1.property)
    · simp [E,h]
  refine (mark_union _ E ?_ hp).trans ?_
  · rintro ω ⟨hw,he⟩
    unfold Low at he
    push Not at he
    obtain ⟨f,hf,P,F,M,h,hh⟩ := he
    exact ⟨(⟨f,hf⟩,P,F,M),h,hw,hh⟩
  · rw [one_div_pow,one_div_pow,mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast requests s ha

/-- The exceptional neighbourhood event is paid for just once. -/
theorem result : UniformGoal := by
  intro r n t p _ s A ha hf
  calc
    _ ≤ 𝔼 ω : Bits r n, (mark (¬Regular ω t) +
        mark (Regular ω t ∧ ¬∀ f ∈ A, Low ω t f)) := by
      refine expect_le_expect fun ω _ => ?_
      by_cases hw : Regular ω t
      · simp [hw]
      exact (mark_mono (fun _ => hw)).trans (le_add_of_nonneg_right (mark_nonneg _))
    _ ≤ (1/2:ℝ)^(t+1) + (1/2:ℝ)^(t+1) := by
      rw [expect_add_distrib]
      exact add_le_add (irregular s) (family_tail s ha hf)
    _ = _ := double_half t

end Ramsey.PruneRandom
