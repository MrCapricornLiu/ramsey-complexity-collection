module
public import Ramsey.UniformMatrix.Prediction
public import Ramsey.CoreFlow.Goal

/-! # Rescaled cut estimates for a pair of labels -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {V : Type} [Fintype V] {W : V → V → ℝ} {p q f g : V → ℝ}
  {k η D A B : ℝ}

theorem cut_abs (h : Cut W k η D) (hp : Dist p k) (hq : Dist q k)
    (ha : 0 ≤ A) (hf : ∀ x, |f x| ≤ A) :
    (∑ y, q y * |deviation W p f y|) ≤ A*(η+D*k) := by
  obtain ⟨u, hu, he⟩ := normalize_test ha hf
  have eq (y) : deviation W p f y = A * deviation W p u y := by
    unfold deviation
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [he]
    ring
  have ht := mul_le_mul_of_nonneg_left ((h p hp u hu).2 q hq) ha
  rw [mul_sum] at ht
  refine le_trans (sum_le_sum fun y _ => ?_) ht
  rw [eq, abs_mul, abs_of_nonneg ha, mul_left_comm]

theorem cut_pair (h : Cut W k η D) (hp : Dist p k) (hq : Dist q k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ x, |f x| ≤ A) (hg : ∀ y, |g y| ≤ B) :
    |∑ y, q y * ∑ x, p x * (f x * g y * (W x y - 1))| ≤ B * (A*(η+D*k)) := by
  have he (y) : (∑ x, p x * (f x * g y * (W x y - 1))) = g y * deviation W p f y := by
    unfold deviation
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have ht := mul_le_mul_of_nonneg_left (cut_abs h hp hq ha hf) hb
  rw [mul_sum] at ht
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => ?_).trans ht)
  rw [he, abs_mul, abs_of_nonneg (hq.nonneg y), abs_mul, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg y) (abs_nonneg _)) (hq.nonneg y)

end Ramsey.CoreLocal
