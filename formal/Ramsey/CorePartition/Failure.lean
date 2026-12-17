module
public import Ramsey.CorePartition.FailureGoal
public import Ramsey.CoreCost.Tangent

/-! # The row discrepancy controls the cost outside any dense subset -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost

variable {I : Type} [Fintype I] {D : I → I → ℝ}

theorem loads_mono (hd : Kernel D) (U T : Finset I) :
    ∑ i ∈ T, load D U i ≤ ∑ i ∈ T, load D univ i :=
  sum_le_sum fun i _ =>
    sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun j _ _ => hd.lo i j)

theorem outside_bounds (hd : Kernel D) (U : Finset I) :
    mass D univ - mass D U ≤ ∑ i ∈ Uᶜ, load D univ i ∧
    (∑ i ∈ Uᶜ, load D univ i) ≤ 2 * (mass D univ - mass D U) := by
  have h₁ : (∑ i ∈ U, load D U i) = 2 * mass D U := by unfold load mass; ring
  have h₂ : (∑ i ∈ U, load D univ i) + ∑ i ∈ Uᶜ, load D univ i =
      2 * mass D univ := by rw [sum_add_sum_compl]; unfold load mass; ring
  have h₃ : (∑ i ∈ U, load D U i) + ∑ i ∈ Uᶜ, load D U i =
      ∑ i ∈ U, load D univ i := by
    rw [sum_add_sum_compl]
    unfold load
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hd.symm j i
  constructor
  · linarith only [h₁,h₂,h₃,loads_mono hd U Uᶜ]
  linarith only [h₁,h₂,loads_mono hd U U]

theorem outside : OutsideGoal := by
  intro I _ D d Δ hd h U
  calc
    _ ≤ ∑ i ∈ Uᶜ, (load D univ i + |load D univ i - d i|) := by
      refine sum_le_sum fun i _ => ?_
      linarith only [neg_le_abs (load D univ i - d i)]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (outside_bounds hd U).2
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans h)

theorem capacity_failure : CapacityFailureGoal := by
  intro I _ D W H Δ z hd hw hcost hr hz hfail
  obtain ⟨U,hu⟩ := not_forall.mp hfail
  have hne : U.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hu
    simp [mass] at hu
  obtain ⟨h₁,h₂⟩ := stability I D hd.lo U hne z hz (le_of_not_ge hu)
  refine ⟨U,hne,h₁,?_,?_⟩
  · have hm : mass D U ≤ H := by
      have hpos : 0 ≤ ∑ i ∈ Uᶜ, load D univ i :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => hd.lo _ _
      linarith only [hcost,(outside_bounds hd U).2,hpos]
    exact h₂.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hm _) (by positivity))
  have hb := outside hd hr U
  rw [← mul_sum] at hb
  linarith only [h₁,hb,(outside_bounds hw U).1,hcost]

end Ramsey.CorePartition
