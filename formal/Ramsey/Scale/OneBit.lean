module
public import Ramsey.Scale.Precise
public import Ramsey.Scale.Tail

/-! # Set just the forward bit of each unordered anchor pair -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

variable {V α : Type} [DecidableEq V] [Fintype α] {t : ℕ}


def triangles (w : Fin t → V) : Finset (V × V) :=
  univ.image fun q : UpperPairs (Fin t) => (w q.val.1,w q.val.2)

theorem triangles_card (w : Fin t → V) : (triangles w).card ≤ t.choose 2 := by
  unfold triangles
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_subtype,Fintype.card_product_filter_lt,Fintype.card_fin]

theorem triangles_iff (w : Fin t → V) (hw : Injective w) (i j : Fin t) :
    (w i,w j) ∈ triangles w ↔ i < j := by
  simp only [triangles,mem_image,mem_univ,true_and,Prod.mk.injEq,hw.eq_iff]
  constructor
  · rintro ⟨⟨⟨x,y⟩,ha⟩,rfl,rfl⟩
    exact ha
  exact fun h => ⟨⟨(i,j),h⟩,rfl,rfl⟩

theorem block_one (w : Fin t → V) (hw : Injective w) (a : Fin t)
    (v : α → V) (hv : Injective v) (hd : ∀ j u, w j ≠ v u) (g : BitsGraph V) :
    ∃ (h : BitsGraph V) (D : Finset (V × V)),
      D.card ≤ t.choose 2 + (extenders w v g).card ∧
      (∀ x y, g x y ≠ h x y → (x,y) ∈ D) ∧ blocked w v h := by
  let C := extenders w v g
  let L := C.image (fun u => (w a,v u))
  let h := fun (x y : V) =>
    if (x,y) ∈ triangles w then !(g y x)
    else if (x,y) ∈ L then g y x else g x y
  have out₁ (u x) : (x,v u) ∉ triangles w := by simp [triangles,hd]
  have out₂ (u x) : (v u,x) ∉ triangles w := by simp [triangles,hd]
  have nom (u j) : (v u,w j) ∉ L := by simp [L,hd]
  have noL (i j) : (w i,w j) ∉ L := by
    simp [L,fun u j => (hd j u).symm]
  have occ (j u) : (w j,v u) ∈ L ↔ u ∈ C ∧ a = j := by
    simp [L,hw.eq_iff,hv.eq_iff]
  refine ⟨h,triangles w ∪ L,?_,?_,⟨hw,?_⟩,?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add (triangles_card w) card_image_le)
  · intro x y hs
    by_contra he
    have hx := not_or.mp (mt mem_union.mpr he)
    exact hs (by simp [h,hx.1,hx.2])
  · intro j l hne
    rcases lt_or_gt_of_ne hne with he|he <;>
      simp [edge,h,triangles_iff w hw,he,not_lt_of_ge he.le,noL]
  intro u hh
  by_cases hu : u ∈ C
  · have hf := hh a
    simp [edge,h,out₁,out₂,occ,hu,nom] at hf
  have hh' (j) : edge g (w j) (v u) = true := by
    simpa [edge,h,out₁,out₂,occ,hu,nom] using hh j
  exact hu (mem_filter.mpr ⟨mem_univ _,fun h' => h' hh'⟩)

end Ramsey.Scale
