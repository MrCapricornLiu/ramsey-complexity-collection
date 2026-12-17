module
public import Ramsey.CorePartition.DrawGoal
public import Ramsey.CorePartition.Calculus
public import Ramsey.CorePartition.Collision

/-! # The cost of four draws with repeated positions -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V X : Type} [Fintype I] [Fintype V] [Fintype X]
  {p : I → V → ℝ} {P : I → X → ℝ} {q : I → X → V → ℝ}

omit [Fintype V] in
theorem atom_four (hP : ProductLaw P) (hq : ∀ i v, (∑ x, P i x * q i x v) = p i v)
    {i j l r : I} (hd : Distinct4 i j l r) (a b c d : V) (w : ℝ) :
    independent P (fun z => q i (z i) a * (q j (z j) b * (q l (z l) c * (q r (z r) d * w)))) =
      p i a * (p j b * (p l c * (p r d * w))) := by
  rw [hP.of_distinct4 hd (fun x y t u => q i x a * (q j y b * (q l t c * (q r u d * w))))]
  simp only [← hq,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  ring

theorem lifted_average (hP : ProductLaw P) (hq : ∀ i v, (∑ x, P i x * q i x v) = p i v)
    {i j l r : I} (hd : Distinct4 i j l r) (U : Table I V) :
    independent P (fun z => lifted (fun t => q t (z t)) U i j l r) = lifted p U i j l r := by
  simp only [lifted,mul_sum,independent_fin]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => atom_four hP hq hd a b c d _

theorem random_law : RandomLawGoal := by
  intro I V X _ _ _ _ p P U q hp hP hq hm hu
  have h (i j l r : I) :
      independent P (fun z => lifted (fun t => q t (z t)) U i j l r) ≤
        lifted p U i j l r + 2 * flag (¬ Distinct4 i j l r) := by
    by_cases hd : Distinct4 i j l r
    · rw [lifted_average hP hm hd]
      simp [flag,hd]
    refine (hP.mean (a:=1) fun z => (le_abs_self _).trans
      (abs_lifted (hq z) hu i j l r)).trans ?_
    simp only [flag,ite_eq_left hd,mul_one]
    linarith only [(abs_le.mp (abs_lifted hp hu i j l r)).1]
  simp only [mixedC4,independent_expect]
  refine (expect_le_expect fun i _ => expect_le_expect fun j _ =>
    expect_le_expect fun l _ => expect_le_expect fun r _ => h i j l r).trans ?_
  simp only [expect_add_distrib,← mul_expect]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (collision I)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end Ramsey.CorePartition
