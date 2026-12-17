module
public import Ramsey.CellBasis.Optimal

/-! # Optimal interpolation on a partition of the binary cube -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellBasis
open Parity CellTree


/-- Every colour occurs. The matching lower bound for arbitrary colour sets
is given by Separates.pieces_le. -/
theorem exact_partition (n d : ℕ) :
    ∃ c : Cube n → Colour n d, Surjective c ∧ Separates d c := by
  obtain ⟨c,hc⟩ := colour_exists n d
  have hs := separates_of_independent hc
  exact ⟨c,hs.onto,hs⟩

theorem split_all (n d : ℕ) : Split n d := by
  obtain ⟨c,_,hs⟩ := exact_partition n d
  exact ⟨c,hs⟩

theorem result : CellGoal := fun n d _ _ => split_all n d

end Ramsey.CellBasis
