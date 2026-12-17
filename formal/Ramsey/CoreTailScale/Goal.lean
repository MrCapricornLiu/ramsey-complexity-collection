module
public import Ramsey.CoreMix.Goal
public import Ramsey.ReserveJanson.ScaleGoal

/-! # The large-projection estimate at a linear cutoff -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreTailScale

open CoreMix ReserveJanson Filter Topology

def Goal : Prop :=
  ∀ (d a τ ν δ : ℝ) (r : ℕ), 0 < d → d ≤ 1/4 → 0 < τ → τ ≤ 1/4 →
    0 < a → a ≤ d*τ/200 → 0 ≤ ν → ν ≤ a → 0 < δ → δ ≤ a →
    ∀ᶠ m : ℕ in atTop, ∀ b : Budget,
      b.coeff (3*m) ≤ 3 → (1+b.η)^(3*m) ≤ 2 → 0 ≤ b.η → 0 < b.τ →
      b.H = (2:ℝ)^((-1+2*a)*(m:ℝ)) → b.z = (1-d)*(m:ℝ) →
      b.ν = ν → b.δ = δ → b.all.height = 2*(2:ℝ)^(4*a*(m:ℝ)) →
      b.all.exceptions = r →
      ∀ t : ℕ, cutoff m τ < t → t ≤ 3*m → b.tailCost (3*m) t ≤ largeError m (d*τ/2)

end Ramsey.CoreTailScale
