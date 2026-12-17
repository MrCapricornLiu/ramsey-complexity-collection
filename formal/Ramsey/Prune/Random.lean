module
public import Ramsey.Prune.Weights

/-! # Uniform correlation bounds for a fixed family of bounded tests -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open Signed

structure Scale (r n t p : ℕ) : Prop where
  large : 8 ≤ t
  positions : r ≤ 2^t
  entropy : 2^(10*t) ≤ p
  width : 2^(256*t)*p ≤ n^2

def UniformGoal : Prop :=
  ∀ (r n t p : ℕ) [NeZero n], Scale r n t p →
    ∀ A : Finset (Side r n → ℝ), A.card ≤ 2^p → (∀ f ∈ A, ∀ X, |f X| ≤ 1) →
    (𝔼 ω : Bits r n, Guards.mark (¬∀ f ∈ A, Low ω t f)) ≤ (1/2:ℝ)^t

end Ramsey.Prune
