module
public import Ramsey.CoreCost.Peel

/-! # Peeling low-load positions in the forward pass -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type} {S T : Finset I} {π : I → ℕ} {j : I} {W : I → I → ℝ}

theorem low_in (s : Finset I) (hs : s.Nonempty) (z : ℝ)
    (h : 2 * mass W s ≤ z * s.card) : ∃ i ∈ s, load W s i ≤ z := by
  by_contra! hh
  have h' : (∑ _ ∈ s, z) < ∑ i ∈ s, load W s i := sum_lt_sum_of_nonempty hs hh
  rw [sum_const,nsmul_eq_mul] at h'
  unfold mass at h
  unfold load at h'
  linarith

theorem erase_last (S : Finset I) (hj : j ∈ T) (hW : W j j = 0) :
    load W (S ∪ T.erase j) j = load W (S ∪ T) j := by
  let U := S ∪ T.erase j
  have he : S ∪ T = insert j U := by
    ext x
    by_cases hx : x = j
    · subst x; simp [hj]
    simp [U,hx]
  rw [he,load,load]
  by_cases hu : j ∈ U
  · rw [insert_eq_of_mem hu]
  rw [sum_insert hu,hW,zero_add]

theorem forward : ForwardGoal := by
  intro I P z T hD hP
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|hne
    · subst T; exact ⟨fun _ => 0,by simp [OrderOn],by simp⟩
    obtain ⟨j,hj,hs⟩ := low_in T hne z (hP T Subset.rfl)
    obtain ⟨π,hπ,h⟩ := ih _ (erase_ssubset hj)
      (fun V hv => hP V (hv.trans (erase_subset _ _)))
    rw [← insert_erase hj]
    have hj' := notMem_erase j T
    refine ⟨_,put_order hj' hπ,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [put_self _ hπ hj',erase_last _ hj (hD _),empty_union]
      exact hs
    rw [put_other _ hπ hj' hi]
    exact h _ hi

end Ramsey.CoreCost
