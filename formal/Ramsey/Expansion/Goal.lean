module
public import Ramsey.Palette.MaximumChallenge

/-! # One small-support involution forcing high dynamic PC degree -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.Palette Ramsey.Palette.Maximum BinaryRamsey

namespace Ramsey.Expansion


/-- The budget is measured relative to the number of colour classes. -/
def target (m L : ℕ) : ℝ :=
  (m:ℝ) * (1 + Real.logb 2 (1 + (L:ℝ) / (2:ℝ)^(partBits m)))

/-- The choice of the involution precedes both the graph representation and
the field. All costs refer to the original dynamic polynomial calculus. -/
def Goal : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, L < 2*(2^partBits m)^2 →
    ∃ p : Names m, Involutive p ∧ p.support.card ≤ L ∧
      ∀ g : RG m, simple g = instanceGraph p →
      ∀ (F : Type) [Field F] (D : ℕ), PC (cliqueInputs (Positions m) F g) D 1 →
        ε * target m L ≤ (D:ℝ)

end Ramsey.Expansion
