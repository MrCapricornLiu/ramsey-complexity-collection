module
public import Ramsey.Palette.MaximumChallenge

/-! # The degree profile just above the slot threshold -/

@[expose] public section
noncomputable section
open Filter Ramsey.Palette Ramsey.Palette.Maximum
namespace Ramsey.Capacity

/-- The number of extra slots that have to be saved. -/
def excess (m L : ℕ) : ℕ := L + 2 ^ partBits m + 1 - 3 * m

/-- Natural division rounds down. The additive linear term covers rounding. -/
def rate (m L : ℕ) : ℕ :=
  let c := 2 ^ partBits m
  m + min c ((excess m L)^2 / c) * (partBits m + 1)

/-- The uniform bound is stated for the original dynamic PC rules. -/
def Goal : Prop :=
  ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, L < 2 * (2 ^ partBits m)^2 →
    ∀ p : Names m, p.support.card ≤ L →
    ∀ g : RG m, simple g = instanceGraph p →
    ∀ (F : Type) [Field F], PC (cliqueInputs (Positions m) F g) (C * rate m L) 1

end Ramsey.Capacity
