module
public import Ramsey.Near.Tradeoff

/-! # Vanishing relative error for arbitrarily slow growth beyond the square root -/

@[expose] public section
noncomputable section
open scoped Classical
open Filter Topology
namespace Ramsey.Near.Tradeoff

def RateGoal : Prop :=
  ∀ t : ℕ → ℕ, Tendsto (fun m => (t m:ℝ) / Real.sqrt m) atTop atTop →
    (∀ᶠ m in atTop, t m < m) →
    (∀ᶠ m in atTop, 1 ≤ t m ∧ Window.bits m + 2 ≤ t m ∧ t m < m) ∧
    Tendsto (fun m => error m (t m)) atTop (𝓝 0) ∧
    Tendsto (fun m => risk m (t m)) atTop (𝓝 0)

end Ramsey.Near.Tradeoff
