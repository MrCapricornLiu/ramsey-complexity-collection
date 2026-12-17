module
public import Ramsey.CoreCost.ProjectionGoal
public import Ramsey.UniformMatrix.WeightedGoal

/-! # Partial laws obtained by omitting some outcomes at each step -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type}

/-- Orientation convention. When sampling i with value y, the multiplier on
a later label v at j is W j i v y. -/
structure Matrix (W : Table I V) : Prop where
  diag : ∀ i u v, W i i u v = 1
  symm : ∀ i j u v, W i j u v = W j i v u
  lo : ∀ i j u v, 0 ≤ W i j u v
  hi : ∀ i j u v, W i j u v ≤ 2

def mix (p : V → ℝ) (s : Finset V) (w : V → (I → V) → ℝ) (x : I → V) :=
  ∑ y ∈ s, p y * w y x

def point (x : I → V) (a : I → V) := flag (a = x)

variable [Fintype V]

/-- A fixed coordinate is sampled at each node. Branches can be dropped.
The factor A measures the loss from normalizing after a weighted update. -/
inductive Flow (W : Table I V) (k A : ℝ) :
    Finset I → (I → V) → (I → V → ℝ) → ((I → V) → ℝ) → Prop
  | done (x : I → V) (p : I → V → ℝ) : Flow W k A ∅ x p (point x)
  | step {S : Finset I} {x : I → V} {p : I → V → ℝ} {i : I}
      (hi : i ∈ S) (hp : ∀ j ∈ S, Dist (p j) k)
      (s : Finset V) (q : V → I → V → ℝ) (w : V → (I → V) → ℝ)
      (dom : ∀ y ∈ s, ∀ j ∈ S.erase i, ∀ v,
        q y j v ≤ A * (p j v * W j i v y))
      (tail : ∀ y ∈ s, Flow W k A (S.erase i) (Function.update x i y) (q y) (w y)) :
      Flow W k A S x p (mix (p i) s w)

def CutAll (W : Table I V) (k η D : ℝ) :=
  ∀ i j, i ≠ j → Cut (W i j) k η D

end Ramsey.CoreFlow
