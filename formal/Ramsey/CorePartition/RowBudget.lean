module
public import Ramsey.CorePartition.SampledRows

/-! # Charging total mass and row deviation to the same absolute errors -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V C : Type} [Fintype I] [Fintype V]
  {p : I → V → ℝ} {A : Table I V} {D : I → I → ℝ} {d : I → ℝ} {r : I → V}

def rowBudget (p : I → V → ℝ) (A : Table I V) (d : I → ℝ) (r : I → V)
    (D : I → I → ℝ) : ℝ :=
  rowDistance D (sampledDegree p A r) + totalFluctuation p A r + targetFluctuation p A d r

theorem rowBudget_nonneg (p : I → V → ℝ) (A : Table I V) (d : I → ℝ) (r : I → V)
    (D : I → I → ℝ) : 0 ≤ rowBudget p A d r D :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

theorem estimate_cost (p : I → V → ℝ) (A : Table I V) (d : I → ℝ) (r : I → V)
    (D : I → I → ℝ) : |mass D univ - inputCost p A| ≤ rowBudget p A d r D := by
  have h₁ : |2*mass D univ - ∑ i, sampledDegree p A r i| ≤
      rowDistance D (sampledDegree p A r) := by
    rw [mass,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have h₂ := (abs_sub_le (2*mass D univ) (∑ i, sampledDegree p A r i)
    (2 * inputCost p A)).trans (add_le_add h₁ (le_refl (totalFluctuation p A r)))
  rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h₂
  unfold rowBudget
  have h₃ : 0 ≤ targetFluctuation p A d r := abs_nonneg _
  linarith only [h₂,h₃,abs_nonneg (mass D univ - inputCost p A)]

theorem estimate_rows (p : I → V → ℝ) (A : Table I V) (d : I → ℝ) (r : I → V)
    (D : I → I → ℝ) : rowDistance D d ≤ inputDeviation p A d + rowBudget p A d r D := by
  have ht : rowDistance D d ≤ rowDistance D (sampledDegree p A r) +
      ∑ i, |sampledDegree p A r i - d i| := by
    rw [rowDistance,rowDistance,← sum_add_distrib]
    exact sum_le_sum fun _ _ => abs_sub_le _ _ _
  have h₁ : (∑ i, |sampledDegree p A r i - d i|) - inputDeviation p A d ≤
      targetFluctuation p A d r := le_abs_self _
  have h₂ : 0 ≤ totalFluctuation p A r := abs_nonneg _
  unfold rowBudget
  linarith only [ht,h₁,h₂]

theorem stable_of_rows {δ : ℝ} (h : rowBudget p A d r D ≤ δ*(Fintype.card I : ℝ)^2) :
    Stable δ p A d D :=
  ⟨(estimate_cost p A d r D).trans h,(estimate_rows p A d r D).trans (add_le_add le_rfl h)⟩

theorem mean_budget [Nonempty I] (hp : ProductLaw p) (ha : Template A)
    {c : I × V → C} {η : ℝ} (hr : Regular (mixedWeight p) (mixedKernel A) c η) (d : I → ℝ) :
    let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
    independent p (fun r => rowBudget p A d r (typed c r J)) ≤
      Fintype.card I * (3 * Real.sqrt (Fintype.card I) + 1) +
      2 * η * (Fintype.card I : ℝ)^2 := by
  dsimp only [rowBudget]
  rw [independent_add,independent_add]
  refine (add_le_add (add_le_add (original_rows hp ha hr) (total_fluctuation hp ha))
    (target_fluctuation hp ha d)).trans_eq ?_
  ring

end Ramsey.CorePartition
