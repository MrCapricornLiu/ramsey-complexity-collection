module
public import Ramsey.CoreCost.Last
public import Ramsey.CoreCost.Reverse

/-! # The positive excess of one ordering is at most half the joint bound -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type} {S T : Finset I} {π : I → ℕ} {i : I} {W : I → I → ℝ}

theorem load_nonneg (hW : Kernel W) (U : Finset I) (i : I) : 0 ≤ load W U i :=
  sum_nonneg (fun _ _ => hW.lo _ _)

theorem join_charge (hW : Kernel W) (hs : Disjoint S T) (m : ℝ) :
    (∑ i ∈ T, (load W S i + load W (S ∪ T) i - m)) =
    2*(mass W (S ∪ T) - mass W S) - m*T.card := by
  have h : (∑ i ∈ S, ∑ j ∈ T, W i j) = ∑ i ∈ T, ∑ j ∈ S, W i j := by
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => hW.symm _ _))
  unfold load mass
  simp only [sum_union hs,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [h]
  ring

theorem high (hW : Kernel W) (hs : Disjoint S T) (m : ℝ) (hm : 0 ≤ m)
    (h : ∀ i ∈ T, m ≤ load W (S ∪ T) i) : ∃ π, OrderOn T π ∧
    excess W m S T π ≤ mass W (S ∪ T) - mass W S - m * T.card / 2 := by
  obtain ⟨π,hπ⟩ := some_order T
  have hh : excess W m S T π + excess W m S T (backwards T π) ≤
    2*(mass W (S ∪ T) - mass W S) - m*T.card := by
    rw [← join_charge hW hs,excess,excess,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← opposite hπ hW hs hi]
    exact base_charge _ _ _ hm (load_nonneg hW _ _) (load_nonneg hW _ _)
      (by rw [opposite hπ hW hs hi]; exact (h i hi).trans (le_add_of_nonneg_left (load_nonneg hW _ _)))
  by_cases hu : excess W m S T π ≤ mass W (S ∪ T) - mass W S - m * T.card / 2
  · exact ⟨π,hπ,hu⟩
  exact ⟨_,reversed hπ,by linarith⟩

theorem order : OrderGoal := by
  intro I W hW m S T hm hs
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∀ i ∈ T, m ≤ load W (S ∪ T) i
    · obtain ⟨π,hπ,he⟩ := high hW hs m hm h
      exact ⟨π,T,hπ,Subset.rfl,he⟩
    push Not at h
    obtain ⟨j,hj,hc⟩ := h
    obtain ⟨π,U,hπ,hU,h⟩ := ih _ (erase_ssubset hj) (hs.mono_right (erase_subset j T))
    have hcost := (erase_last S hj (hW.diag j)).trans_le hc.le
    refine ⟨put (T.erase j) π j,U,?_,hU.trans (erase_subset _ _),?_⟩
    · simpa only [insert_erase hj] using put_order (notMem_erase j T) hπ
    have he := put_cost S hπ (notMem_erase j T) m hcost
    rw [insert_erase hj] at he
    exact he.trans_le h

end Ramsey.CoreCost
