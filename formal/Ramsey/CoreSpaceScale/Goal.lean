module
public import Ramsey.ReserveJanson.Sparse

/-! # Simultaneous room for the seed alphabet and the final label domains -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreSpaceScale

open ReserveJanson Filter Topology

def Goal : Prop :=
  ∀ (a σ : ℝ), 0 < a → a ≤ 1/8 → 0 < σ → σ ≤ 1/8 → ∀ M : ℕ,
    ∃ (ζ : ℝ) (L : ℕ → ℕ), 0 < ζ ∧ ζ < 1 ∧ ∀ᶠ m : ℕ in atTop,
      (2:ℝ)^(ζ*(m:ℝ)) ≤ L m ∧ 0 < L m ∧
      1/(bucketSize m:ℝ) ≤ (2:ℝ)^(-2*σ*(m:ℝ)) ∧
      8*(m:ℝ)^2*(L m:ℝ)^(M^2)*localFloor m a ≤ bucketSize m ∧
      8*(m:ℝ)^2*fullSize m 48 3 ≤ bucketSize m

end Ramsey.CoreSpaceScale
