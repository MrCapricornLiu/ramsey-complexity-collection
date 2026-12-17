module
public import Ramsey.CoreFlow.Support

/-! # Reachable terminal assignments use only positive multipliers -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V]
  {W B : Table I V} {k A η D : ℝ} {x z : I → V} {p : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I}

omit [Fintype I] in
theorem Flow.positive (h : Flow W k A S x p w) (hW : Matrix W)
    (hz : w z ≠ 0) : (∀ i ∈ S, 0 < p i (z i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, W i j (z i) (z j) ≠ 0 := by
  induction h with
  | done => simp
  | @step S x p i hi hp s q w dom tail ih =>
    obtain ⟨hs,hz'⟩ := step_value tail hz
    rw [hz'] at hz
    obtain ⟨hpos,hw⟩ := ih _ hs (right_ne_zero_of_mul hz)
    have hother (j : I) (hj : j ∈ S.erase i) :
        0 < A * (p j (z j) * W j i (z j) (z i)) :=
      (hpos j hj).trans_le (dom _ hs j hj _)
    have hne (j : I) (hj : j ∈ S.erase i) : W j i (z j) (z i) ≠ 0 := by
      intro hn
      have hh := hother j hj
      rw [hn,mul_zero,mul_zero] at hh
      exact (lt_irrefl _ hh)
    constructor
    · intro j hj
      apply lt_of_le_of_ne ((hp j hj).nonneg _)
      by_cases hji : j = i
      · subst j; exact Ne.symm (left_ne_zero_of_mul hz)
      intro hn
      have hh := hother j (mem_erase.mpr ⟨hji,hj⟩)
      rw [← hn,zero_mul,mul_zero] at hh
      exact lt_irrefl _ hh
    intro j hj l hl
    by_cases hj' : j = i
    · subst j
      by_cases hl' : l = i
      · subst l; rw [hW.diag]; norm_num
      rw [hW.symm]
      exact hne l (mem_erase.mpr ⟨hl',hl⟩)
    have hj'' := mem_erase.mpr ⟨hj',hj⟩
    by_cases hl' : l = i
    · subst l; exact hne j hj''
    exact hw j hj'' l (mem_erase.mpr ⟨hl',hl⟩)

end Ramsey.CoreFlow
