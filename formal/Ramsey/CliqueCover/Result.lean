module
public import Ramsey.CliqueCover.Guess
public import Ramsey.CliqueCover.Bounds

/-! # Two-sided coordinate prediction on every finite alphabet -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CliqueCover


/-- The chosen integer parameters also give a bound with coefficient 13. -/
theorem explicit_cover (M : ℕ) (hM : 2 ≤ M) :
    0 < rows (width M) ∧
    (rows (width M):ℝ) ≤ 13 * (M:ℝ)^2 * (Real.log M)^2 ∧
    CliqueLift.Cover M (rows (width M)) :=
  ⟨rows_pos _,rows_bound hM,cover_of_bound hM (row_estimate hM (Nat.le_ceil _))⟩

theorem result : Goal := by
  intro M hM
  obtain ⟨hs,hb,hc⟩ := explicit_cover M hM
  refine ⟨_,hs,hb.trans ?_,hc⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (sq_nonneg _)

end Ramsey.CliqueCover
