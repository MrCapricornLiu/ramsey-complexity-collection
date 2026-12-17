module
public import Ramsey.CoreLocal.RowGoal

/-! # A centered sign perturbation of a finite probability vector -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {V : Type} [Fintype V]

/-- The centered sign has mean zero and pairs with the row function
to give exactly its mean absolute deviation. -/
theorem centered_step {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (hm : (∑ v, p v) = 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (f : V → ℝ) (d : ℝ) (hd : (∑ v, p v * f v) = d) :
    ∃ r : V → ℝ, (∑ v, r v) = 0 ∧ (∀ v, |r v| ≤ θ*p v) ∧
      (∑ v, r v * f v) = θ/2 * (∑ v, p v * |f v - d|) := by
  let s (v : V) : ℝ := if d ≤ f v then 1 else -1
  let a := ∑ v, p v * s v
  have hs (v : V) : |s v| = 1 := by unfold s; split <;> norm_num
  have ha : |a| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hm.le)
    exact sum_le_sum fun v _ => by rw [abs_mul, abs_of_nonneg (hp v), hs, mul_one]
  have he (v : V) : s v * (f v - d) = |f v - d| := by
    unfold s
    split
    next h => rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
    next h => rw [neg_one_mul, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
  let r (v : V) := θ/2 * (p v * (s v - a))
  refine ⟨r,?_,?_,?_⟩
  · simp only [r, ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, hm, one_mul]
    unfold a
    ring
  · intro v
    have h : |s v-a| ≤ 2 := (abs_sub _ _).trans (by linarith only [ha,hs v])
    simp only [r, abs_mul, abs_of_nonneg (div_nonneg hθ (by norm_num : (0:ℝ) ≤ 2)),
      abs_of_nonneg (hp v)]
    calc
      _ ≤ θ/2*(p v*2) := by gcongr; exact hp v
      _ = _ := by ring
  · have ht (v : V) : r v * f v =
        θ/2 * (p v * |f v-d| + p v * s v * d - p v * f v * a) := by
      rw [← he]
      unfold r
      ring
    simp only [ht, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, hd]
    unfold a
    ring

end Ramsey.CoreLocal
