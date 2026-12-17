module
public import Ramsey.Implant.Insert

/-! # A single external clique forces interpolation on its link -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

variable {ι X F : Type} [DecidableEq ι] [Field F]
    {g h : BitsGraph (ι × X)} {S T J V W : Finset ι} {i : ι} {z : X}
    {U : Submodule F (X → F)} {r : ℕ}

theorem necessary {A : Set X} (ho : complete g J z) (hi : i ∉ J)
    (h : ∀ x, links g J z i x ↔ x ∈ A) (hr : Through U g (J.card+1)) :
    Spectrum.Determines U A := by
  intro f hf hz
  let w : Arr ι X F := fun x => if ∀ j ∈ J, x j = z then f (x i) else 0
  have hl : w ∈ low U i := by
    intro x
    have he (v : X) : (∀ j ∈ J, update x i v j = z) ↔ ∀ j ∈ J, x j = z := by
      refine forall_congr' (fun j => forall_congr' fun hj => ?_)
      rw [update_of_ne (show j ≠ i from by rintro rfl; exact hi hj)]
    by_cases ha : ∀ j ∈ J, x j = z
    · simp only [w,he,ite_eq_left ha,update_self]
      exact hf
    simp only [w,he,ite_eq_right ha]
    exact U.zero_mem
  have hv : w ∈ vanish F ((graph g).K (insert i J)) := by
    intro x hx
    unfold w
    split
    · rename_i hfix
      apply hz _ ((h _).mp ?_)
      intro j hj
      simpa [hfix j hj] using (clique _).mp hx j (mem_insert_of_mem hj) i
        (mem_insert_self _ _) (show j ≠ i from by rintro rfl; exact hi hj)
    rfl
  have hd := hr (insert i J) (card_insert_le _ _) i (mem_insert_self _ _) ∅ (empty_subset _)
    (show w ∈ _ ⊓ _ from ⟨hl,(show vanish F ((graph g).K (insert i J)) ≤ _
      from le_sup_left) hv⟩)
  have hv' : w ∈ vanish F ((graph g).K J) := by simpa [lows,erase_insert hi] using hd
  funext u
  let x := update (fun _ => z) i u
  have he (j) (hj : j ∈ J) : x j = z :=
    update_of_ne (show j ≠ i from by rintro rfl; exact hi hj) _ _
  have hx : (graph g).K J x := (clique _).mpr fun j hj l hl hne => by
    rw [he j hj,he l hl]
    exact ho _ hj _ hl hne
  have hxi : x i = u := update_self _ _ _
  have hl' := hv' x hx
  rw [show w x = f u by unfold w; rw [ite_eq_left he,hxi]] at hl'
  exact hl'

end Ramsey.Implant
