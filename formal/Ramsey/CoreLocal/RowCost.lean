module
public import Ramsey.CoreLocal.RowGoal

/-! # Linear and quadratic terms of the input cost on signed vectors -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition
variable {I V : Type} [Fintype I] [Fintype V] {A : Table I V} {p q : I → V → ℝ}

theorem sum_degree (q p : I → V → ℝ) (A : Table I V) :
    (∑ i, ∑ u, q i u * degree p A i u) =
      ∑ i, ∑ j, ∑ u, ∑ v, q i u * p j v * A i j u v := by
  simp only [degree, mul_sum, mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

theorem degree_swap (ha : Template A) (q p : I → V → ℝ) :
    (∑ i, ∑ u, q i u * degree p A i u) = ∑ i, ∑ u, p i u * degree q A i u := by
  rw [sum_degree, sum_degree, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [ha.symm j i, mul_comm (q j v)]

theorem inputCost_eq (p : I → V → ℝ) (A : Table I V) :
    inputCost p A = (∑ i, avgDegree p A i) / 2 := by
  simp only [inputCost, avgDegree, sum_degree]

theorem inputCost_sub (ha : Template A) (p q : I → V → ℝ) :
    inputCost (p-q) A = inputCost p A - (∑ i, ∑ u, q i u * degree p A i u) + inputCost q A := by
  have h := degree_swap ha q p
  simp only [inputCost_eq, avgDegree, degree, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib] at *
  linarith only [h]

theorem inputCost_quadratic (ha : Template A) {θ : ℝ} (hq : ∀ i v, |q i v| ≤ θ * p i v) :
    inputCost q A ≤ θ^2 * inputCost p A := by
  simp only [inputCost, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  have h := mul_le_mul (hq i u) (hq j v) (abs_nonneg _) ((abs_nonneg _).trans (hq i u))
  rw [← abs_mul] at h
  refine le_trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) (ha.lo i j u v)) ?_
  exact le_of_eq (by ring)

end Ramsey.CoreLocal
