module
public import Ramsey.CellDag.Plan
public import Ramsey.CellDag.Lens
public import Ramsey.CellDag.Price

/-! # The work after all one-position interpolation cells have been selected -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open Local Local.Search BinaryRamsey CellTree

variable {m : ℕ}

def centre (c : Bool) (T : Finset (Position m)) (v : Position m → Vert m) : Set (Assignment m) :=
  {x | x none = c ∧ ∀ i ∈ T, atName i x = v i}

def pool (g : RG m) (c : Bool) (T : Finset (Position m)) (v : Position m → Vert m) :=
  if (T.image v).card = T.card then common g c (T.image v) else ∅

def TerminalGoal : Prop :=
  ∀ m : ℕ, 32 ≤ m → ∀ (g : RG m) (n : ℕ) (L : Rows g n) (R : Finset (Position m))
    (H : Pairs m → Fin 3 → Local.Point m → Bool → Prop), Cached R L H →
    ∀ (c : Bool) (T : Finset (Position m)) (v : Position m → Vert m), T ⊆ R →
    ∀ (I : Position m → Finset (Vert m)),
      (∀ i, Interp (degree m - 1) (I i)) →
      (∀ i, Interp (half m) (I i ∩ pool g c T v)) →
      ∀ S : Set (Assignment m), Closed S → S ⊆ centre c T v →
        (∀ x ∈ S, ∀ i, atName i x ∈ I i) → Solve L S (tests m)

end Ramsey.CellDag
