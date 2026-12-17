module
public import Ramsey.Core.ReduceCells
public import Ramsey.Core.ReducePrefix

@[expose] public section

/-! # Exact product cost after removing one selector

The initial rule allows any consequence of one original clause. Use the
first-violation partition of a minimum unsatisfiable subfamily. Its cells
give both the initial lines and the shared dictionary.
-/

noncomputable section
open scoped Classical
namespace Ramsey.Core

open Parity (Point ProductProof SupportedBy)

variable {σ I : Type} {B : I → Finset (σ × Bool)} {w u n : ℕ}

/-- This lower bound holds at every factor degree. -/
theorem products_lower [Fintype σ] (hm : IsLeast (coreSizes B) u)
    (π : ProductProof (SupportedBy (inputs B)) w n) : u ≤ π.used.card := by
  obtain ⟨T,ht,hs,hc⟩ := π.small_basis
  choose i hi using fun f : T => (supported_iff _).mp (hs f.val f.property)
  have hv : (T.attach.image i).card ∈ coreSizes B := by
    refine ⟨T.attach.image i,rfl,?_⟩
    push Not
    intro x
    obtain ⟨f,hf,hx⟩ := hc x
    let j : T := ⟨f,hf⟩
    exact ⟨i j, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),hi j x hx⟩
  exact (hm.2 hv).trans (Finset.card_image_le.trans (by simpa using ht))

/-- Any unsatisfiable subfamily of size u gives a proof with 2u−1 lines
and at most u distinct nonzero product functions. -/
theorem selector_upper [Fintype σ] [DecidableEq σ] (y : σ) (hw : 1 ≤ w)
    (hB : ∀ i, ((B i).filter fun l => l.1 ≠ y).card ≤ w)
    (hm : u ∈ coreSizes B) :
    ∃ π : ProductProof (SupportedBy (inputs B)) w (2*u-1), π.used.card ≤ u := by
  obtain ⟨U,hu,hx⟩ := hm
  push Not at hx
  let e : Fin u ≃ U := (Fintype.equivFinOfCardEq (by simpa using hu)).symm
  let C (i : Fin u) := B (e i).val
  have hc (x : Point σ) : ∃ i, ∀ l ∈ C i, x l.1 ≠ l.2 := by
    obtain ⟨j,hj,h⟩ := hx x
    exact ⟨e.symm ⟨j,hj⟩,by simpa [C] using h⟩
  obtain ⟨D,hp,hs,hd⟩ := selector_partition C y hw (fun i => hB (e i).val) hc
  have hl (i) : SupportedBy (inputs B) {x | D i x ≠ 0} :=
    (supported_iff _).mpr ⟨(e i).val,hs i⟩
  obtain ⟨P⟩ := Parity.partition_products D hp hl hd
  obtain ⟨π,_,hπ⟩ := P.products
  exact ⟨π,hπ⟩

/-- At positive factor degree w, it suffices that each clause has at most
w literals outside the selector. The optimum is the minimum core size. -/
theorem products_selector [Fintype σ] [DecidableEq σ] (y : σ) (hw : 1 ≤ w)
    (hB : ∀ i, ((B i).filter fun l => l.1 ≠ y).card ≤ w)
    (hm : IsLeast (coreSizes B) u) : IsLeast (productCounts B w) u := by
  obtain ⟨π,hπ⟩ := selector_upper y hw hB hm.1
  refine ⟨⟨_,π,le_antisymm hπ (products_lower hm π)⟩,?_⟩
  rintro _ ⟨_,P,rfl⟩
  exact products_lower hm P

end Ramsey.Core
