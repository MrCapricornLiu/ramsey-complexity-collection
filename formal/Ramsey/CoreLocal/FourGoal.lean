module
public import Ramsey.CoreLocal.General
public import Ramsey.CoreLocal.CycleGoal
public import Ramsey.CorePartition.Goal

/-! # The two directions of the weighted cut and four-cycle comparison -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition

def CutOfFourGoal : Prop :=
  ∀ {X : Type} [Fintype X] {μ : X → ℝ} {J : X → X → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 → (∀ x y, J x y = J y x) →
    ∀ S T : Finset X, |rectangle μ J S T|^4 ≤ four μ J

def FourOfCutGoal : Prop :=
  ∀ {X : Type} [Fintype X] {μ : X → ℝ} {J : X → X → ℝ} {ε : ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 → (∀ x y, |J x y| ≤ 1) →
    CutBound μ J ε → |four μ J| ≤ 4*ε

def MixedGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (p : I → V → ℝ) (U : Table I V),
    four (mixedWeight p) (mixedKernel U) = mixedC4 p U

end Ramsey.CoreLocal
