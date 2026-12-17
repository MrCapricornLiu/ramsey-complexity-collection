module
public import Ramsey.Prune.Strength

/-! # A quadratic loss for overlapping premises and a linear loss for partitions -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open Local
open Parity (K Func V)

variable {X σ : Type} [Fintype X] {d l r : ℕ} {μ : X → ℝ}
  {u : X → Bits σ} {a b δ : ℝ} {C D E : Line σ K} {A : Set (Query σ)}

theorem overlap_identity (h : ∀ x, falsifies C x → falsifies D x ∨ falsifies E x)
    (μ : X → ℝ) (u : X → Bits σ) (f : Func σ) :
    integral μ u (carrier u C) f =
      integral μ u (carrier u D ∩ carrier u C) f +
      integral μ u (carrier u E ∩ carrier u C) f -
      integral μ u (carrier u E ∩ carrier u C ∩ carrier u D) f := by
  unfold integral
  rw [← expect_add_distrib,← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  have hu : x ∈ carrier u C → x ∈ carrier u D ∨ x ∈ carrier u E := h (u x)
  simp only [Set.mem_inter_iff,Guards.mark]
  by_cases hc : x ∈ carrier u C
  · rcases hu hc with hd|he
    · by_cases he : x ∈ carrier u E <;> simp [hc,hd,he]
    by_cases hd : x ∈ carrier u D <;> simp [hc,hd,he]
  simp [hc]

theorem overlap (hc : Bound d C) (hd : Bound d D)
    (h : ∀ x, falsifies C x → falsifies D x ∨ falsifies E x)
    (h₁ : Small d μ u (carrier u D) a) (h₂ : Small d μ u (carrier u E) b) :
    Small d μ u (carrier u C) (a+2*b) := by
  intro f hf
  have ha := abs_le.mp (h₁.cut hc f hf)
  have hb := abs_le.mp (h₂.cut hc f hf)
  have hab := abs_le.mp ((h₂.cut hc).cut hd f hf)
  rw [overlap_identity h]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Branch_bound (h : Branch A d C l) : Bound d C := by cases h <;> assumption

def LeafCost (d : ℕ) (μ : X → ℝ) (u : X → Bits σ) (A : Set (Query σ)) (δ : ℝ) :=
  ∀ P ∈ A, ∃ T : Set X, {x | booleanEval P (u x) = 1} ⊆ T ∧ Small d μ u T δ

theorem charge {l r : ℕ} (hd : 0 ≤ δ) (h : r ≤ l) :
    (l:ℝ)^2*δ + 2*((r:ℝ)^2*δ) ≤ ((l:ℝ)+r)^2*δ := by
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ hd
  have hr : (r:ℝ) ≤ l := by exact_mod_cast h
  nlinarith

theorem branch_cost (hc : LeafCost d μ u A δ) (hd : 0 ≤ δ) (h : Branch A d C l) :
    Small d μ u (carrier u C) ((l:ℝ)^2*δ) := by
  induction h with
  | leaf hd hp hs =>
    rw [Nat.cast_one,one_pow,one_mul]
    obtain ⟨T,hT,h⟩ := hc _ hp
    exact h.shrink hd (fun x hx => hT (show booleanEval _ (u x) = 1 from hs _ hx))
  | @join C D E l r hC hl hr cov ha hb =>
    rw [Nat.cast_add]
    rcases le_total r l with h|h
    · exact (overlap hC (Branch_bound hl) cov ha hb).more (charge hd h)
    rw [add_comm (l:ℝ) r]
    exact (overlap hC (Branch_bound hr) (fun x hx => (cov x hx).symm) hb ha).more (charge hd h)

theorem partition_cost (hc : LeafCost d μ u A δ) (hd : 0 ≤ δ) (h : ClauseTree A d C l) :
    Small d μ u (carrier u C) ((l:ℝ)*δ) := by
  induction h with
  | leaf hd hp hs =>
    rw [Nat.cast_one,one_mul]
    obtain ⟨T,hT,h⟩ := hc _ hp
    exact h.shrink hd (fun x hx => hT (show booleanEval _ (u x) = 1 from hs _ hx))
  | @fork C D E l r _ _ _ cov disj ha hb =>
    intro f hf
    have he : integral μ u (carrier u C) f =
        integral μ u (carrier u D) f + integral μ u (carrier u E) f := by
      unfold integral
      rw [← expect_add_distrib]
      apply expect_congr rfl
      intro x _
      have h := disj (u x)
      simp only [carrier,Set.mem_ofPred_eq,cov,Guards.mark]
      by_cases hD : falsifies D (u x)
      · have hE : ¬falsifies E (u x) := h hD
        simp [hD,hE]
      by_cases hE : falsifies E (u x) <;> simp [hD,hE]
    rw [he,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add (ha f hf) (hb f hf)).trans (by linarith))

theorem lower_of_small (h : Small d μ u (carrier u C) a) (hf : ∀ x, falsifies C x) :
    (𝔼 x, μ x) ≤ a := by
  have ha := h _ (Submodule.zero_mem _)
  have h' := le_trans (le_abs_self _) ha
  simpa [integral,carrier,hf,ch,Guards.mark] using h'

end Ramsey.Prune
