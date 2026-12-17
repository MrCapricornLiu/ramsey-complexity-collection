module
public import Ramsey.Scale.Budget

/-! # Encode any list of at most n distinct oriented changes -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

variable {b k n : ℕ}

theorem enumerate {X : Type} [DecidableEq X] (D : Finset X) (hd : D.card ≤ n) :
    ∃ f : Fin n → Option X, ∀ x, Odd ((univ.filter (fun j => f j = some x)).card) ↔ x ∈ D := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=↥D) (β:=Fin n) (by simpa using hd)
  let f := fun j => (partialInv e j).map Subtype.val
  have read (x j) : f j = some x ↔ ∃ h : x ∈ D, e ⟨x,h⟩ = j := by
    constructor
    · unfold f
      cases h : partialInv e j with
      | none => simp
      | some a =>
        simp only [Option.map_some,Option.some.injEq]
        rintro rfl
        exact ⟨a.property,(e.injective.isPartialInv _ _).mp h⟩
    · rintro ⟨h,rfl⟩
      simp [f,partialInv_left e.injective]
  refine ⟨f,fun x => ?_⟩
  by_cases hx : x ∈ D
  · have hh : univ.filter (fun j => f j = some x) = {e ⟨x,hx⟩} := by
      ext j
      simp [read,hx,eq_comm]
    simp [hh,hx]
  have hh : univ.filter (fun j => f j = some x) = ∅ := by
    ext j
    simp [read,hx]
  simp [hh,hx]

theorem encode (g h : BitsGraph (Fin k × Vert b)) (D : Finset (Place b k))
    (hd : D.card ≤ n) (hD : ∀ x y, g x y ≠ h x y → (x,y) ∈ D) :
    ∃ ed : Fin n → Option (Place b k),
      changed ed (restrictRows Prod.mk g) = restrictRows Prod.mk h := by
  let C := D.filter (fun p => g p.1 p.2 ≠ h p.1 p.2)
  obtain ⟨ed,he⟩ := enumerate C ((card_filter_le _ _).trans hd)
  refine ⟨ed,?_⟩
  funext i x
  refine Prod.ext rfl ?_
  funext j y
  have hc (u v) : (u,v) ∈ C ↔ g u v ≠ h u v :=
    ⟨fun t => (mem_filter.mp t).2,fun t => mem_filter.mpr ⟨hD u v t,t⟩⟩
  simp only [changed,restrictRows,he,hc]
  exact (show ∀ a c : Bool, xor a (decide (a ≠ c)) = c by decide) _ _

end Ramsey.Scale
