module
public import Ramsey.Scale.Challenge

/-! # Breaking a fixed test by a small adaptive set of changes -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024

/-- The budget includes space for the clique and a small excess over the expected
number of extensions into the monomial support. -/
def AttackGoal : Prop :=
  ∀ (b k n : ℕ) (u : ℝ), 512 ≤ b → b/8 ≤ k → 0 ≤ u → u ≤ 1/2 →
    ((b/8-1:ℕ):ℝ)^2 + (1+3*u)*(2*scale b) ≤ n →
    (𝔼 a : Sample (Fin k) (Vert b) Unit,
      flag (¬ ∃ ed : Fin n → Option (Place b k),
        Fails (sampled (alwaysOn (Fin k)) (changed ed a)))) ≤ Real.exp (-(u^2*(2*scale b)))

end Ramsey.Scale
