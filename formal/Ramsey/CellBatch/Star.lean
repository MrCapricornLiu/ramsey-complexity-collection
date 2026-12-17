module
public import Ramsey.CellDag.BatchGoal

/-! # Completing every position pair incident to the exceptional positions -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBatch
open CellDag BinaryRamsey Local Local.Search
open Parity (K V Func)

variable {m : ℕ}

def incident (R : Finset (Position m)) : Finset (Pairs m) :=
  univ.filter fun i => i.val.1 ∈ R ∨ i.val.2 ∈ R

/-- Put an exceptional endpoint first. Strict ordering of the original
pair makes this encoding injective even when both endpoints are exceptional. -/
theorem incident_le (R : Finset (Position m)) :
    (incident R).card ≤ R.card * (3*m) := by
  let f (i : Pairs m) := if i.val.1 ∈ R then i.val else i.val.swap
  have hn (i j : Pairs m) : i.val ≠ j.val.swap := by
    intro h
    have hi := i.property
    rw [h] at hi
    exact lt_asymm j.property hi
  have hi : Injective f := by
    intro i j h
    unfold f at h
    split_ifs at h
    · exact Subtype.ext h
    · exact (hn i j h).elim
    · exact (hn j i h.symm).elim
    · exact Subtype.ext (Prod.swap_injective h)
  have hm : Set.MapsTo f ↑(incident R) ↑(R ×ˢ (univ : Finset (Position m))) := by
    intro i h
    have he := (mem_filter.mp h).2
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    unfold f
    split
    · assumption
    · exact he.resolve_left (by assumption)
  simpa [Position] using card_le_card_of_injOn f hm hi.injOn

def completed (U : Finset (Near.Idx m)) (R : Finset (Position m)) : Finset (Near.Idx m) :=
  U ∪ (incident R ×ˢ univ)

theorem completed_le (U : Finset (Near.Idx m)) (R : Finset (Position m)) :
    (completed U R).card ≤ U.card + R.card*(3*m)*(2^m)^2 := by
  have hc : (univ : Finset (Point m)).card = (2^m)^2 := by
    simp [Point,Pair,pow_add,sq]
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  rw [card_product,hc]
  exact Nat.mul_le_mul_right _ (incident_le R)

theorem mem_completed {R : Finset (Position m)} (U : Finset (Near.Idx m))
    (i : Pairs m) (hi : i.val.1 ∈ R ∨ i.val.2 ∈ R) (z : Point m) :
    (i,z) ∈ completed U R :=
  mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,mem_univ _⟩)

end Ramsey.CellBatch
