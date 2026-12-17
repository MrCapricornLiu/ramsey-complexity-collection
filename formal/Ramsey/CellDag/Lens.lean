module
public import Ramsey.CellDag.Cover

/-! # A cover usable both before and after checking the stars -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open Parity

variable {m : ℕ}

structure Lens (S : Finset (Vert m)) (p : ℕ) (I : Fin 10000 → Finset (Vert m)) : Prop where
  large : ∀ j, Interp (degree m - 1) (I j)
  small : ∀ j, Interp (half m) (I j ∩ S)
  freq : ∀ v, rate p ≤ (univ.filter fun j => v ∈ I j).card

def LensGoal : Prop :=
  ∀ m : ℕ, 32 ≤ m → Volumes m →
    (∃ J : Bool → Finset (Vert m),
      (∀ i, Interp (degree m - 1) (J i)) ∧ ∀ x, ∃ i, x ∈ J i) ∧
    ∀ p, p = 1 ∨ p = 2 → ∀ S : Finset (Vert m),
      Density (half m) (if p = 1 then 81 else 65) 100 S → ∃ I, Lens S p I

end Ramsey.CellDag
