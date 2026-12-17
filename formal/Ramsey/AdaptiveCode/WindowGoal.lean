module
public import Ramsey.AdaptiveCode.ViewGoal

/-! # Parameters for sum proofs in the weighted rank estimate -/
@[expose] public section
noncomputable section
open Filter
namespace Ramsey.AdaptiveCode

structure Window (k r Q d t : ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  small : z ≤ 1/4
  steps : 2*(Q*(Q*t)) ≤ 16*r*d
  thin : (k:ℝ) * (2:ℝ)^(256*r) * z^d ≤ 1/2
  tail : z^t * ((2:ℝ)^(256*r))^k ≤ Real.exp (-(z*t)/2)

def WindowGoal : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 → 0 < δ →
    ∀ w Q : ℕ, 1 ≤ w → 1 ≤ Q → ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∃ (d t : ℕ) (z : ℝ), d*w ≤ ⌊δ*m⌋₊ ∧ Window (3*m) (scale ε m) Q d t z ∧
        4 * (2:ℝ)^(c*(m:ℝ)^2) ≤ Real.exp (z*t/2)

end Ramsey.AdaptiveCode
