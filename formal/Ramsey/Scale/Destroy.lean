module
public import Ramsey.Scale.Tail

/-! # Modify the planted clique and only the true extensions -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

variable {V α : Type} [DecidableEq V] [Fintype α] {t : ℕ}

theorem destroy (w : Fin t → V) (hw : Injective w) (a : Fin t)
    (v : α → V) (hv : Injective v) (hd : ∀ j u, w j ≠ v u) (g : BitsGraph V) :
    ∃ (h : BitsGraph V) (D : Finset (V × V)),
      D.card ≤ t^2 + (extenders w v g).card ∧
      (∀ x y, g x y ≠ h x y → (x,y) ∈ D) ∧ blocked w v h := by
  let B := univ.image w
  let C := extenders w v g
  let L := C.image (fun u => (w a,v u))
  let h := fun (x y : V) =>
    if x ∈ B ∧ y ∈ B then decide (∃ j l, w j = x ∧ w l = y ∧ j < l)
    else if (x,y) ∈ L then g y x else g x y
  have hw' (j) : w j ∈ B := mem_image_of_mem w (mem_univ j)
  have hv' (u) : v u ∉ B := by simp [B,hd]
  have nom (u j) : (v u,w j) ∉ L := by simp [L,hd]
  have occ (j u) : (w j,v u) ∈ L ↔ u ∈ C ∧ a = j := by
    simp [L,hw.eq_iff,hv.eq_iff]
  refine ⟨h,(B ×ˢ B) ∪ L,?_,?_,⟨hw,?_⟩,?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    simp [sq,B,card_image_of_injective _ hw]
  · intro x y hs
    by_contra he
    have hx := not_or.mp (mt mem_union.mpr he)
    exact hs (by simp [h,mt mem_product.mpr hx.1,hx.2])
  · intro j l hne
    rcases lt_or_gt_of_ne hne with he|he <;>
      simp [edge,h,hw',hw.eq_iff,he,not_lt_of_ge he.le]
  intro u hh
  by_cases hu : u ∈ C
  · have hf := hh a
    simp [edge,h,hv' u,occ,hu,nom] at hf
  have hh' (j) : edge g (w j) (v u) = true := by
    simpa [edge,h,hv' u,occ,hu,nom] using hh j
  exact hu (mem_filter.mpr ⟨mem_univ _,fun h' => h' hh'⟩)

end Ramsey.Scale
