module
public import Ramsey.Implant.Budget
public import Ramsey.Implant.Replace
public import Ramsey.Scale.Tail

/-! # Only the original common neighbours need deletions -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
open Ramsey.Scale (avoids extenders extension_tail)
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i a₀ : Positions m} {J : Finset (Positions m)} {z : Vert b} {g : RG m}

def marked (P : Positions m → Vert b → Vert m) (J : Finset (Positions m)) (z : Vert b)
    (j : Fin J.card) := P (J.equivFin.symm j) z

theorem at_mark (P : Positions m → Vert b → Vert m) (J : Finset (Positions m)) (z : Vert b)
    (x : Vert m) :
    (¬avoids (marked P J z) x g) ↔ ∀ j ∈ J, edge g (P j z) x = true := by
  rw [avoids,not_not]
  constructor
  · intro h j hj
    simpa [marked] using h (J.equivFin ⟨j,hj⟩)
  exact fun h j => h _ (J.equivFin.symm j).property

theorem charge (hp : Injective (uncurry P)) (hi : i ∉ J) (a₀ : Positions m)
    (A : Finset (Vert b)) :
    edgeCost g (replace P i a₀ J z A g)
      ((J.card:ℝ)^2+J.card*A.card+(extenders (marked P J z) (P i) g).card) := by
  let N := J.image (fun j => P j z)
  let X := A.image (P i)
  let L := extenders (marked P J z) (P i) g
  let C := L.image (fun x => (P a₀ z,P i x))
  let D := (N ×ˢ N) ∪ (N ×ˢ X) ∪ C
  let q := replace P i a₀ J z A g
  have hq : induced P q = edit A (induced P g) i a₀ J z := replaced P i a₀ J z A g hp
  have hn : N.card ≤ J.card := card_image_le
  have hx : X.card ≤ A.card := card_image_le
  have bound : D.card ≤ J.card^2 + J.card*A.card + L.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) card_image_le)
    · rw [card_product,sq]
      exact Nat.mul_le_mul hn hn
    · rw [card_product]
      exact Nat.mul_le_mul hn hx
  refine ⟨D,by exact_mod_cast bound,?_⟩
  have aux (x y : Vert m) (h : edge g x y ≠ edge q x y)
      (hh : (∃ j ∈ J, P j z = x) ∧ ((∃ j ∈ J, P j z = y) ∨ ∃ u, P i u = y)) :
      (x,y) ∈ D := by
    obtain ⟨⟨j,hj,rfl⟩,hy⟩ := hh
    have hj' : P j z ∈ N := mem_image_of_mem _ hj
    rcases hy with hy|⟨u,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hj',mem_image.mpr hy⟩))
    by_cases hu : u ∈ A
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hj',mem_image_of_mem _ hu⟩))
    change edge (induced P g) (j,z) (i,u) ≠ edge (induced P q) (j,z) (i,u) at h
    rw [hq,edit_pair _ _ hi _ hj,want,ite_eq_right (show u ∉ (A : Set (Vert b)) from hu)] at h
    have ht : links (induced P g) J z i u ∧ j = a₀ := by
      by_contra h'
      exact h (ite_eq_right h').symm
    have hs : u ∈ L := mem_filter.mpr ⟨mem_univ _,(at_mark P J z _).mpr ht.1⟩
    exact mem_union_right _ (mem_image.mpr ⟨u,hs,by rw [ht.2]⟩)
  intro x y he
  rcases allowed P i a₀ J z A g x y he with h|h
  · exact .inl (aux x y he h)
  · exact .inr (aux y x (by rw [symmetric _ y x,symmetric _ y x]; exact he) h)

end Ramsey.Implant
