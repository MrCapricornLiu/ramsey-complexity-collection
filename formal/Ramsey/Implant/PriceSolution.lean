module
public import Ramsey.Implant.Forced
public import Ramsey.Implant.Replace

/-! # The three costs are attained by a fixed deletion choice -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g h : RG m} {A : Finset (Vert b)}


theorem affordable (hp : Injective (uncurry P)) (hi : i ∉ J) (a₀ : ↥J) :
    edgeCost g (replace P i a₀ J z A g) (price P i J z g A) := by
  let f := fun _ : Vert b => a₀
  let Q := bills P i J z g A f
  let D := Q.image (pair P i z)
  let q := replace P i a₀ J z A g
  have hq : induced P q = edit A (induced P g) i a₀ J z := replaced P i a₀ J z A g hp
  have hc : D.card ≤ price P i J z g A := card_image_le.trans_eq (bills_card f)
  refine ⟨D,by exact_mod_cast hc,?_⟩
  have inner (j l : ↥J) (hlt : j < l) (he : edge g (P j z) (P l z) ≠ edge q (P j z) (P l z)) :
      (P j z,P l z) ∈ D := by
    refine mem_image.mpr ⟨Sum.inl ⟨(j,l),hlt⟩,inl_mem_disjSum.mpr
      (mem_filter.mpr ⟨mem_univ _,?_⟩),rfl⟩
    change edge g (P j z) (P l z) ≠ edge (induced P q) (j,z) (l,z) at he
    rw [hq,edit_complete _ _ _ _ _ _ _ j.2 _ l.2 (fun h => hlt.ne (Subtype.ext h))] at he
    exact Bool.eq_false_iff.mpr he
  have aux (x y : Vert m) (he : edge g x y ≠ edge q x y)
      (hh : (∃ j ∈ J, P j z = x) ∧ ((∃ j ∈ J, P j z = y) ∨ ∃ u, P i u = y)) :
      (x,y) ∈ D ∨ (y,x) ∈ D := by
    obtain ⟨⟨j,hj,rfl⟩,hy⟩ := hh
    rcases hy with ⟨l,hl,rfl⟩|⟨u,rfl⟩
    · rcases lt_trichotomy j l with h|h|h
      · exact .inl (inner ⟨j,hj⟩ ⟨l,hl⟩ h he)
      · subst l
        simp [edge] at he
      · exact .inr (inner ⟨l,hl⟩ ⟨j,hj⟩ h (by rw [symmetric _ _ _,symmetric q]; exact he))
    refine .inl (mem_image.mpr ⟨Sum.inr (⟨j,hj⟩,u),inr_mem_disjSum.mpr ?_,rfl⟩)
    change edge g (P j z) (P i u) ≠ edge (induced P q) (j,z) (i,u) at he
    rw [hq,edit_pair _ _ hi _ hj,want] at he
    by_cases hu : u ∈ A
    · rw [ite_eq_left (show u ∈ (A : Set (Vert b)) from hu)] at he
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hu,Bool.eq_false_iff.mpr he⟩)
    rw [ite_eq_right (show u ∉ (A : Set (Vert b)) from hu)] at he
    have ht : links (induced P g) J z i u ∧ j = a₀ := by
      by_contra h'
      exact he (ite_eq_right h').symm
    exact mem_union_right _ (mem_image.mpr
      ⟨u,mem_filter.mpr ⟨mem_univ _,hu,ht.1⟩,Prod.ext (Subtype.ext ht.2.symm) rfl⟩)
  intro x y he
  rcases allowed P i a₀ J z A g x y he with h|h
  · exact aux x y he h
  exact (aux y x (by rw [symmetric _ y x,symmetric _ y x]; exact he) h).symm

theorem price_solution : PriceGoal := by
  intro m b P hp i J hi hne z g A
  refine ⟨⟨?_,?_⟩,cap⟩
  · obtain ⟨j,hj⟩ := hne
    let q := replace P i j J z A g
    have hq : induced P q = edit A (induced P g) i j J z := replaced P i j J z A g hp
    refine ⟨q,⟨⟨?_,?_⟩,?_⟩,affordable hp hi ⟨j,hj⟩⟩
    · intro x y he
      exact Subtype.ext ((labels_eq hp).mp he).1
    · intro x y hxy
      change edge (induced P q) (x,z) (y,z) = true
      rw [hq]
      exact edit_complete _ _ _ _ _ _ _ x.2 _ y.2 (fun he => hxy (Subtype.ext he))
    · intro x
      change links (induced P q) J z i x ↔ x ∈ A
      rw [hq]
      exact edit_link _ _ hi hj _ _
  · rintro n ⟨h,hh,hc⟩
    exact (forced hp hi hne hh hc).1

end Ramsey.Implant
