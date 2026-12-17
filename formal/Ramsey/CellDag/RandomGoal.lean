module
public import Ramsey.CellDag.Demand

/-! # Two separate estimates before the final union bound -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey

def CommonRows {m : ℕ} (g : RG m) :=
  ∀ (c : Bool) (T : Finset (Vert m)), T.card = roots m →
    (common g c T).card ≤ 2^(largeWidth m)

def CommonGoal : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (𝔼 G : SimpleGraph (Vert m),
      flag (¬∀ (u : Equiv.Perm (Vert m)) (g : RG m), simple g = reindex u G → CommonRows g))
      ≤ 2 * (1/2:ℝ)^m

def SingleGoal : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ c : Bool,
    (𝔼 g : RG m, flag (¬(exceptions g c 81).card ≤ ordinaryCap m ∨
      ¬(exceptions g c 65).card ≤ rareCap m)) ≤ 2 * (1/2:ℝ)^(m*2^m+m)

end Ramsey.CellDag
