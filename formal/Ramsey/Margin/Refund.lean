module
public import Ramsey.Implant.Forced
public import Ramsey.Implant.Replace

/-! # Undo the mandatory changes without charging for multiple deletions at a common neighbour -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
set_option synthInstance.maxSize 1024
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g h : RG m} {A : Finset (Vert b)}


def reserve (P : Positions m → Vert b → Vert m) (i : Positions m)
    (J : Finset (Positions m)) (z : Vert b) (g : RG m) (A : Finset (Vert b)) (x y : Vert m) :=
  let pin := fun v => ∃ j ∈ J, P j z = v
  let dst := fun v => pin v ∨ ∃ u, P i u = v ∧ (u ∈ A ∨ common P i J z g u)
  (pin x ∧ dst y) ∨ (pin y ∧ dst x)

def restored (P : Positions m → Vert b → Vert m) (i : Positions m)
    (J : Finset (Positions m)) (z : Vert b) (g h : RG m) (A : Finset (Vert b)) : RG m :=
  fun x y => if reserve P i J z g A x y then g x y else h x y

theorem restored_edge (x y) :
    edge (restored P i J z g h A) x y =
      if reserve P i J z g A x y then edge g x y else edge h x y := by
  have hs : reserve P i J z g A y x ↔ reserve P i J z g A x y := or_comm
  by_cases ht : reserve P i J z g A x y <;> simp [edge,restored,hs,ht]

theorem reserved (f : Vert b → ↥J) (q : Address J b) (hq : q ∈ bills P i J z g A f) :
    reserve P i J z g A (pair P i z q).1 (pair P i z q).2 := by
  rcases q with q|q
  · exact .inl ⟨⟨_,q.val.1.2,rfl⟩,.inl ⟨_,q.val.2.2,rfl⟩⟩
  refine .inl ⟨⟨_,q.1.2,rfl⟩,.inr ⟨q.2,rfl,?_⟩⟩
  rcases mem_union.mp (inr_mem_disjSum.mp hq) with hs|hs
  · exact .inl (mem_filter.mp hs).2.1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  exact .inr (mem_filter.mp hx).2.2

theorem refund (hp : Injective (uncurry P)) (hi : i ∉ J) (hne : J.Nonempty)
    (hh : requested P i J z h A) {n : ℕ} (hc : edgeCost g h (↑(price P i J z g A + n : ℕ))) :
    edgeCost g (restored P i J z g h A) n := by
  obtain ⟨D,hd,hs⟩ := hc
  have hdn : D.card ≤ price P i J z g A + n := by exact_mod_cast hd
  obtain ⟨f,hf⟩ := mandatory (g:=g) hne hh
  let Q := bills P i J z g A f
  let u := pair (J:=J) P i z
  let v := fun q => if u q ∈ D then u q else (u q).swap
  have hsub : Q.image v ⊆ D := by
    intro p h'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    have he : u q ∈ D ∨ (u q).swap ∈ D := hs _ _ (hf q hq)
    unfold v
    split <;> tauto
  have hinj : Injective v := by
    intro q q' he
    dsimp only [v] at he
    split_ifs at he
    · exact pair_inj hp hi he
    · exact False.elim (forward hp hi q q' he)
    · exact False.elim (forward hp hi q' q he.symm)
    · exact pair_inj hp hi (Prod.swap_injective he)
  have hcard : (Q.image v).card = price P i J z g A :=
    (card_image_of_injective _ hinj).trans (bills_card f)
  refine ⟨D \ Q.image v,?_,?_⟩
  · rw [card_sdiff_of_subset hsub,hcard]
    exact_mod_cast (show D.card - price P i J z g A ≤ n by omega)
  have aux (x y) (ht : ¬reserve P i J z g A x y) : (x,y) ∉ Q.image v := by
    intro he
    obtain ⟨q,hq,heq⟩ := mem_image.mp he
    have hr : reserve P i J z g A (v q).1 (v q).2 := by
      dsimp only [v]
      split
      · exact reserved f q hq
      · exact or_comm.mp (reserved f q hq)
    rw [heq] at hr
    exact ht hr
  intro x y he
  rw [restored_edge] at he
  split at he
  · contradiction
  rename_i hr
  rcases hs x y he with hd|hd
  · exact .inl (mem_sdiff.mpr ⟨hd,aux _ _ hr⟩)
  exact .inr (mem_sdiff.mpr ⟨hd,aux _ _ (mt or_comm.mp hr)⟩)

end Ramsey.Margin
