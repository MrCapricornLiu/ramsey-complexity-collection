module
public import Ramsey.CoreLocal.RowCost
public import Ramsey.CoreLocal.RowStep

/-! # Row stability of near-minimizers on a multiplicative neighborhood -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition

theorem rowImprovement : RowImprovementGoal := by
  intro I V _ _ p A θ hp ha hθ hhalf
  have h (i : I) := centered_step (hp.nonneg i) (hp.mass i) hθ
    (degree p A i) (avgDegree p A i) rfl
  choose r hr hr' hr'' using h
  have bound (i : I) (v : V) : p i v/2 ≤ (p-r) i v ∧ (p-r) i v ≤ 2*p i v := by
    have h := abs_le.mp (hr' i v)
    simp only [Pi.sub_apply]
    constructor <;> linarith only [h,hp.nonneg i v,mul_le_mul_of_nonneg_right hhalf (hp.nonneg i v)]
  refine ⟨p-r,⟨?_,?_⟩,bound,?_⟩
  · intro i
    simp only [Pi.sub_apply, sum_sub_distrib, hp.mass, hr, sub_zero]
  · intro i v
    exact le_trans (div_nonneg (hp.nonneg i v) (by norm_num)) (bound i v).1
  · rw [inputCost_sub ha]
    have hspread : (∑ i, ∑ v, r i v * degree p A i v) = θ/2 * rowSpread p A := by
      simp only [hr'', rowSpread, ← mul_sum]
    linarith only [hspread,inputCost_quadratic ha hr']

theorem rowStability : RowStabilityGoal := by
  intro I V _ _ p A ν m hp ha hν hsmall hu hl
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos_of_pos hν
  have hθ : Real.sqrt ν ≤ 1/2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hsmall]⟩
  obtain ⟨q,hq,hb,hi⟩ := rowImprovement hp ha hs.le hθ
  rw [Real.sq_sqrt hν.le] at hi
  have hu' : inputCost p A ≤ (9/4)*m^2 :=
    hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hsmall]) (sq_nonneg m))
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc, mul_left_comm (Real.sqrt ν) 9, ← sq, Real.sq_sqrt hν.le]
  linarith only [hi,hu,hl q hq hb,mul_le_mul_of_nonneg_left hu' hν.le,
    mul_nonneg hν.le (sq_nonneg m)]

end Ramsey.CoreLocal
