module
public import Ramsey.CliqueLift.Goal

/-! # A palette packing by greedy deletion -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueScale

/-- Every palette of size j*b admits a packed family with a common
size bound, independently of its particular colours. -/
def PackingGoal : Prop :=
  ∀ k b s j : ℕ, 0 < k → 0 < s → s ≤ k → 0 < j → j*b ≤ k →
    ∃ D : ℕ, 0 < D ∧ j^b ≤ k^(2*s) * D ∧ CliqueLift.Pack k b s j D

end Ramsey.CliqueScale
