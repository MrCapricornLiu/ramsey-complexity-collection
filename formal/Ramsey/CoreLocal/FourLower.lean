module
public import Ramsey.CoreLocal.FourGoal

/-! # A weighted Cauchy–Schwarz estimate for four-cycles -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition Real
variable {X : Type} [Fintype X] {μ : X → ℝ}

private theorem restricted_square (hn : ∀ x, 0 ≤ μ x) (hm : (∑ x, μ x) = 1)
    (S : Finset X) (f : X → ℝ) :
    (∑ x ∈ S, μ x * f x)^2 ≤ ∑ x, μ x * (f x)^2 := by
  have hs : (∑ x ∈ S, μ x) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hn x).trans_eq hm
  have hc := sum_mul_sq_le_sq_mul_sq S (fun x => √(μ x)) (fun x => √(μ x) * f x)
  have he (x) : √(μ x) * (√(μ x) * f x) = μ x * f x := by
    rw [← mul_assoc, ← sq, sq_sqrt (hn x)]
  have he' (x) : √(μ x)^2 = μ x := sq_sqrt (hn x)
  simp_rw [he, mul_pow, he'] at hc
  refine hc.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun x _ _ => mul_nonneg (hn x) (sq_nonneg _)))
  exact mul_le_of_le_one_left (sum_nonneg fun x _ => mul_nonneg (hn x) (sq_nonneg _)) hs

private def common (μ : X → ℝ) (J : X → X → ℝ) (y z : X) : ℝ :=
  ∑ x, μ x * J x y * J x z

private theorem square_expansion (μ : X → ℝ) (J : X → X → ℝ) (T : Finset X) :
    (∑ x, μ x * (∑ y ∈ T, μ y * J x y)^2) =
      ∑ y ∈ T, μ y * ∑ z ∈ T, μ z * common μ J y z := by
  simp only [sq, sum_mul_sum, common]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring

private theorem four_expansion (μ : X → ℝ) (J : X → X → ℝ)
    (hs : ∀ x y, J x y = J y x) :
    (∑ y, μ y * ∑ z, μ z * common μ J y z ^ 2) = four μ J := by
  simp only [sq, sum_mul_sum, common, four]
  simp only [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [hs y x, hs z w]
  ring

theorem cut_of_four : CutOfFourGoal := by
  intro X _ μ J hn hm hs S T
  let f := fun x => ∑ y ∈ T, μ y * J x y
  have hr : rectangle μ J S T = ∑ x ∈ S, μ x * f x := by
    simp only [rectangle, f, mul_sum, mul_assoc]
  have h : (∑ x ∈ S, μ x * f x)^2 ≤ ∑ y ∈ T, μ y * ∑ z ∈ T, μ z * common μ J y z :=
    (restricted_square hn hm S f).trans_eq (square_expansion μ J T)
  rw [hr, show 4 = 2*2 by rfl, pow_mul, sq_abs]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  refine (restricted_square hn hm T (fun y => ∑ z ∈ T, μ z * common μ J y z)).trans ?_
  rw [← four_expansion μ J hs]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (restricted_square hn hm T (common μ J y)) (hn y)

end Ramsey.CoreLocal
