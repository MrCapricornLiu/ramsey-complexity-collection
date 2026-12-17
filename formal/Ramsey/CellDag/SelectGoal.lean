module
public import Ramsey.CellDag.Choose

/-! # Selecting one centre or paying for an exceptional tuple -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey CellTree

def SelectionGoal : Prop :=
  ∀ m w : ℕ, 32 ≤ m → Volumes m → ∀ (g : RG m) (n : ℕ) (L : Rows g n)
    (R : Finset (Position m)) (J : Bool → Finset (Vert m)),
    R.card = roots m → Halves J → Stored L ∅ → RowsOk g →
    (∀ (c : Bool) (T : Finset (Position m)) (v : Position m → Vert m) (p : ℕ),
      T ⊆ R → (p = 1 ∨ p = 2) →
      Density (half m) (if p = 1 then 81 else 65) 100 (pool g c T v) →
      Solve L (centre c T v) (grid m w p)) →
    Solve L Set.univ (budget m w)

end Ramsey.CellDag
