module
public import Ramsey.PruneRandom.Twist

/-! # A high-moment tail without conditioning on the neighbourhood event -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.PruneRandom
open Signed Prune
open Guards (mark mark_of mark_not mark_nonneg mark_mono mark_union avg_product)

variable {r n t p : ℕ} {P F M : Finset (Edge r)}

def breach (t : ℕ) (f : Side r n → ℝ) (P F M : Finset (Edge r)) (ω : Bits r n) :=
  Regular ω t ∧ (1/2:ℝ)^(48*t*M.card) < |𝔼 X, f X * blend ω P F X|

/-- If one reroll is regular, the absolute coefficient bound holds for
the fixed base sample. The whole fresh tensor remains uniform in the
moment estimate. Otherwise no reroll contributes to the event. -/
theorem reroll_tail [NeZero n] (s : Prune.Scale r n t p) (h : Legal t P F M)
    {f : Side r n → ℝ} (hf : ∀ X, |f X| ≤ 1) (ω : Bits r n) :
    (𝔼 θ, mark (breach t f P F M (reroll M θ ω))) ≤ (1/2:ℝ)^(8*p) := by
  by_cases he : ∃ θ, Regular (reroll M θ ω) t
  · obtain ⟨θ₀,hθ₀⟩ := he
    have hc (X : Side r n) : |coeff ω P F M f X| ≤ 2^(8*t*M.card) := by
      rw [← twist_abs h ω θ₀]
      exact coeff_bound s.positions s.large h hf hθ₀ X
    have hs : SplitKeys (address M n) := packing_keys M h.pack (h.sub.trans h.force)
    have hn : 4*(p:ℝ) / (Fintype.card (Pair n):ℝ) ≤
        ((1/2:ℝ)^(64*t))^2 * (1/2:ℝ)^8 := by
      simpa [Pair,Fintype.card_prod,pow_two] using tensor_scale s
    have hm := tensor_tail hs (coeff ω P F M f) (by positivity) hc p
      (by positivity : 0 < (1/2:ℝ)^(64*t)) (by positivity : 0 ≤ (1/2:ℝ)^8) hn
    rw [Fintype.card_coe] at hm
    refine le_trans ?_ (hm.trans ?_)
    · refine expect_le_expect fun θ _ => mark_mono fun hb => ?_
      have ht := hb.2
      rw [twist_average h] at ht
      exact (loss t M.card).trans_lt ht
    · rw [← pow_mul,← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h.pos))
  · apply expect_le univ_nonempty
    intro θ _
    rw [mark_not (fun hb => he ⟨θ,hb.1⟩)]
    positivity

theorem single_tail [NeZero n] (s : Prune.Scale r n t p) (h : Legal t P F M)
    {f : Side r n → ℝ} (hf : ∀ X, |f X| ≤ 1) :
    (𝔼 ω, mark (breach t f P F M ω)) ≤ (1/2:ℝ)^(8*p) := by
  rw [reroll_avg M]
  exact expect_le univ_nonempty (fun ω _ => reroll_tail s h hf ω)

end Ramsey.PruneRandom
