module
public import Ramsey.Implant.Edit
public import Ramsey.Implant.Ramsey

/-! # Transfer the restricted graph edits to precisely the allowed pairs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {m b : ℕ} (P : Positions m → Vert b → Vert m)
    (i a : Positions m) (J : Finset (Positions m)) (z : Vert b) (A : Set (Vert b)) (g : RG m)


def induced : BitsGraph (Positions m × Vert b) := fun u v => g (P u.1 u.2) (P v.1 v.2)

theorem can (j l : Positions m) (x y : Vert b)
    (he : ¬CanEdit P i J z (P j x) (P l y)) :
    edit A (induced P g) i a J z (j,x) (l,y) = g (P j x) (P l y) := by
  by_cases h : ordinary J z j x
  · simp [edit,h,induced]
  obtain ⟨hj,hx⟩ := not_not.mp h
  subst x
  by_cases h' : ordinary J z l y
  · have hn : l ≠ i := by
      rintro rfl
      exact he (.inl ⟨⟨j,hj,rfl⟩,.inr ⟨y,rfl⟩⟩)
    simp [edit,h,h',hn,induced]
  obtain ⟨hl,rfl⟩ := not_not.mp h'
  exact False.elim (he (.inl ⟨⟨j,hj,rfl⟩,.inl ⟨l,hl,rfl⟩⟩))

def replace : RG m := fun x y =>
  if CanEdit P i J z x y then
    match partialInv (uncurry P) x, partialInv (uncurry P) y with
    | some u,some v => edit A (induced P g) i a J z u v
    | _,_ => g x y
  else g x y

theorem replaced (hp : Injective (uncurry P)) :
    induced P (replace P i a J z A g) = edit A (induced P g) i a J z := by
  funext ⟨j,x⟩ ⟨l,y⟩
  have hn (u v) : partialInv (uncurry P) (P u v) = some (u,v) := partialInv_left hp (u,v)
  change replace P i a J z A g (P j x) (P l y) = _
  by_cases h : CanEdit P i J z (P j x) (P l y)
  · simp [replace,h,hn]
  rw [can P i a J z A g j l x y h]
  simp [replace,h]

theorem allowed (x y) (he : edge g x y ≠ edge (replace P i a J z A g) x y) :
    CanEdit P i J z x y := by
  by_contra h
  have h' : ¬CanEdit P i J z y x := fun hh => h (or_comm.mp hh)
  exact he (by simp [edge,replace,h,h'])

end Ramsey.Implant
