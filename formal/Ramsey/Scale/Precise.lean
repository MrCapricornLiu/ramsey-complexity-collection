module
public import Ramsey.Scale.Budget

/-! # A budget counting only one change per unordered pair -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale



set_option synthInstance.maxSize 1024

def PreciseGoal : Prop :=
  ∀ (b k : ℕ) (u : ℝ), 512 ≤ b → b/8 ≤ k → 0 ≤ u → u ≤ 1/2 →
    let t := b/8-1
    let n := ⌊(t.choose 2:ℝ) + (1+3*u)*(2*scale b)⌋₊
    (𝔼 a : Sample (Fin k) (Vert b) Unit,
      flag (¬ ∃ ed : Fin n → Option (Place b k),
        Fails (sampled (alwaysOn (Fin k)) (changed ed a)))) ≤ Real.exp (-(u^2*(2*scale b)))

end Ramsey.Scale
