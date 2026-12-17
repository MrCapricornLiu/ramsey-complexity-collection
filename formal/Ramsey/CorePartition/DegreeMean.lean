module
public import Ramsey.CorePartition.Variance
public import Ramsey.CorePartition.StableRepGoal

/-! # The sampled full row sums and deviations have small total fluctuations -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V : Type} [Fintype I] [Fintype V] {p : I → V → ℝ} {A : Table I V}

def sampledDegree (p : I → V → ℝ) (A : Table I V) (r : I → V) (i : I) :=
  degree p A i (r i)

def totalFluctuation (p : I → V → ℝ) (A : Table I V) (r : I → V) : ℝ :=
  |(∑ i, sampledDegree p A r i) - 2 * inputCost p A|

def targetFluctuation (p : I → V → ℝ) (A : Table I V) (d : I → ℝ) (r : I → V) : ℝ :=
  |(∑ i, |sampledDegree p A r i - d i|) - inputDeviation p A d|

theorem degree_limits (hp : ProductLaw p) (ha : Template A) (i : I) (u : V) :
    0 ≤ degree p A i u ∧ degree p A i u ≤ Fintype.card I := by
  refine ⟨sum_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hp.nonneg _ _) (ha.lo _ _ _ _)),?_⟩
  have h (j : I) : (∑ v, p j v * A i j u v) ≤ 1 :=
    (sum_le_sum (fun v _ => mul_le_of_le_one_right (hp.nonneg _ _) (ha.hi _ _ _ _))).trans_eq
      (hp.mass j)
  exact (sum_le_sum (fun j _ => h j)).trans_eq (by simp)

theorem degree_range (hp : ProductLaw p) (ha : Template A) (i : I) (u v : V) :
    |degree p A i u - degree p A i v| ≤ Fintype.card I := by
  obtain ⟨hu,hu'⟩ := degree_limits hp ha i u
  obtain ⟨hv,hv'⟩ := degree_limits hp ha i v
  rw [abs_le]
  constructor <;> linarith only [hu,hu',hv,hv']

theorem degrees_sum (p : I → V → ℝ) (A : Table I V) :
    (∑ i, ∑ u, p i u * degree p A i u) = 2 * inputCost p A := by
  rw [inputCost,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [degree,mul_sum,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

theorem total_fluctuation (hp : ProductLaw p) (ha : Template A) :
    independent p (totalFluctuation p A) ≤ Real.sqrt (Fintype.card I) * Fintype.card I := by
  have he := fluctuation hp (Nat.cast_nonneg _) (degree_range hp ha)
  rw [degrees_sum] at he
  exact he

theorem target_fluctuation (hp : ProductLaw p) (ha : Template A) (d : I → ℝ) :
    independent p (targetFluctuation p A d) ≤ Real.sqrt (Fintype.card I) * Fintype.card I := by
  refine fluctuation hp (f:=fun i v => |degree p A i v - d i|) (Nat.cast_nonneg _) ?_
  intro i u v
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact degree_range hp ha i u v

end Ramsey.CorePartition
