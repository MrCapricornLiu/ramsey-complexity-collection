module
public import Ramsey.CoreCost.ProjectionGoal

/-! # Weighted four-cycles on a finite space -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost

variable {X I V : Type}

/-- The four vertices are independent draws, with repetitions allowed. -/
def four [Fintype X] (μ : X → ℝ) (J : X → X → ℝ) : ℝ :=
  ∑ a, μ a * ∑ b, μ b * ∑ c, μ c * ∑ d, μ d *
    (J a b * J b c * J c d * J d a)

def mixedWeight [Fintype I] (p : I → V → ℝ) (x : I × V) : ℝ :=
  p x.1 x.2 / (Fintype.card I : ℝ)

def mixedKernel (U : Table I V) (x y : I × V) : ℝ :=
  U x.1 y.1 x.2 y.2

end Ramsey.CoreLocal
