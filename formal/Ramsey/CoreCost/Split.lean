module
public import Ramsey.CoreCost.ProjectionGoal

/-! # A first point and the ordered mass identity -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type} {S T : Finset I} {π : I → ℕ} {i j : I} {B : I → I → ℝ}

structure First (T : Finset I) (π : I → ℕ) (i : I) : Prop where
  key : i ∈ T
  low : ∀ j ∈ T.erase i, π i < π j

theorem first_of (hπ : Set.InjOn π ↑T) (hT : T.Nonempty) : ∃ i, First T π i := by
  obtain ⟨i,hi,h⟩ := exists_min_image T π hT
  refine ⟨i,hi,?_⟩
  intro j hj
  obtain ⟨hne,hm⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (h j hm) fun he => hne (hπ hm hi he.symm)

theorem First.empty (hf : First T π i) (S : Finset I) :
    preceding S T π i = S := by
  have h : T.filter (fun j => π j < π i) = ∅ := by
    rw [filter_eq_empty_iff]
    intro j hj h
    exact (hf.low j (mem_erase.mpr ⟨by rintro rfl; exact lt_irrefl _ h,hj⟩)).not_ge h.le
  simp [preceding,h]

theorem First.drop (hf : First T π i) (S : Finset I) (hj : j ∈ T.erase i) :
    preceding S T π j = preceding (insert i S) (T.erase i) π j := by
  ext x
  by_cases hx : x = i
  · subst x; simp [preceding,hf.key,hf.low j hj]
  simp [preceding,hx]

theorem First.partition (hf : First T π i) (hs : Disjoint S T) :
    Disjoint (insert i S) (T.erase i) ∧ insert i S ∪ T.erase i = S ∪ T := by
  constructor
  · rw [disjoint_insert_left]
    exact ⟨notMem_erase _ _,hs.mono_right (erase_subset _ _)⟩
  rw [insert_union,← union_insert,insert_erase hf.key]

theorem mass_insert (hB : Kernel B) (hi : i ∉ S) :
    mass B (insert i S) = mass B S + load B S i := by
  have he : (∑ j ∈ S, B j i) = ∑ j ∈ S, B i j :=
    sum_congr rfl fun j _ => hB.symm j i
  simp only [mass,load,sum_insert hi,sum_add_distrib,hB.diag,he]
  ring

theorem before_ne (hs : Disjoint S T) (π : I → ℕ) (hi : i ∈ T) :
    i ∉ preceding S T π i := by
  simp [preceding,disjoint_right.mp hs hi]

theorem split_mass (hB : Kernel B) (hs : Disjoint S T) (hπ : Set.InjOn π ↑T) :
    mass B (S ∪ T) = mass B S + ∑ i ∈ T, load B (preceding S T π i) i := by
  induction T using Finset.strongInductionOn generalizing S with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with ht|ht
    · subst T; simp
    obtain ⟨i,hf⟩ := first_of hπ ht
    obtain ⟨hd,he⟩ := hf.partition hs
    have hj := ih _ (erase_ssubset hf.key) hd (hπ.mono (coe_subset.mpr (erase_subset _ _)))
    rw [he,mass_insert hB (disjoint_right.mp hs hf.key)] at hj
    rw [hj]
    conv_rhs => rw [← add_sum_erase _ _ hf.key,hf.empty]
    rw [add_assoc]
    congr 2
    exact sum_congr rfl fun j h => by rw [hf.drop S h]

end Ramsey.CoreCost
