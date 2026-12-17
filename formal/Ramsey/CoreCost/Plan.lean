module
public import Ramsey.CoreCost.Capacity
public import Ramsey.CoreCost.Tangent

/-! # One total budget gives the two orderings under any margin -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type} {D : I → I → ℝ} {S T : Finset I} {z : ℝ}

theorem mono_set (h : ∀ i j, 0 ≤ D i j) (hS : S ⊆ T) :
    mass D S ≤ mass D T := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans (b:=∑ i ∈ S, ∑ j ∈ T, D i j) ?_ ?_
  · exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hS (fun j _ _ => h i j)
  exact sum_le_sum_of_subset_of_nonneg hS fun i _ _ => sum_nonneg fun j _ => h i j

theorem control (h : ∀ i j, 0 ≤ D i j) (hz : 0 ≤ z) (hT : mass D T ≤ 2*z^2) (hS : S ⊆ T) :
    mass (charge D) S ≤ z * S.card := by
  rcases S.eq_empty_or_nonempty with he|hne
  · subst S; simp [mass]
  have hpos : 0 < (S.card:ℝ) := by exact_mod_cast hne.card_pos
  have hp : 0 < ((S.card:ℝ)+2*z)^2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  have hb := (mono_set h hS).trans hT
  apply le_trans (support_line h S (S.card:ℝ) z)
  have h₁ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(S.card:ℝ)^2)
  have h₂ : 0 ≤ (S.card:ℝ)*z*((S.card:ℝ)-2*z)^2 := by positivity
  linarith only [h₁,h₂]

theorem plan_bound : PlanGoal := by
  intro I D z T h hd hz hT
  have hd' (i : I) : plan D i i = 0 := by simp [plan,defer,hd]
  have hctl : ∀ S ⊆ T, mass (charge D) S ≤ z * S.card :=
    fun _ hs => control h hz hT hs
  refine ⟨hctl,forward I _ z T hd' (fun V hv => ?_),?_⟩
  · rw [← mass_charge]; exact hctl _ hv
  intro B F m E S hb hzm hs hB hF
  apply on_union (D:=charge D) hb m z E S (T \ S) (hz.trans hzm)
    (disjoint_left.mpr (fun _ hi h' => (mem_sdiff.mp h').2 hi)) hzm
    _ hB hF (fun _ _ => le_rfl) (fun i j => by rw [← two_mul]; exact le_rfl)
  rwa [union_sdiff_of_subset hs]

end Ramsey.CoreCost
