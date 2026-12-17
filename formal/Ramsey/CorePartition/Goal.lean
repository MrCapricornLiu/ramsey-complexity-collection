module
public import Ramsey.GraphModel

/-! # Weak regularity on an arbitrary finite probability space

The block averages use the whole square, including pairs drawn from the same
position. The test weight can depend arbitrarily on the ordered pair of cells.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

variable {X C : Type}

def rectangle (μ : X → ℝ) (A : X → X → ℝ) (S T : Finset X) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, μ x * μ y * A x y

def CutBound (μ : X → ℝ) (A : X → X → ℝ) (ε : ℝ) : Prop :=
  ∀ S T : Finset X, |rectangle μ A S T| ≤ ε

variable [Fintype X]

def cell (c : X → C) (i : C) : Finset X := univ.filter (fun x => c x = i)

def density (μ : X → ℝ) (A : X → X → ℝ) (c : X → C) (i j : C) : ℝ :=
  rectangle μ A (cell c i) (cell c j) /
    rectangle μ (fun _ _ => 1) (cell c i) (cell c j)

def step (μ : X → ℝ) (A : X → X → ℝ) (c : X → C) (x y : X) : ℝ :=
  density μ A c (c x) (c y)

def Regular (μ : X → ℝ) (A : X → X → ℝ) (c : X → C) (ε : ℝ) : Prop :=
  ∀ w : C → C → ℝ, (∀ i j, |w i j| ≤ 1) →
    CutBound μ (fun x y => w (c x) (c y) * (A x y - step μ A c x y)) ε

def RegularityGoal : Prop :=
  ∀ (ε : ℝ) (n : ℕ), 0 < ε → 1 ≤ n * ε^2 →
  ∀ (X : Type) [Fintype X] (μ : X → ℝ) (A : X → X → ℝ),
    (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
    (∀ x y, 0 ≤ A x y) → (∀ x y, A x y ≤ 1) →
  ∃ (C : Type) (_ : Fintype C) (c : X → C),
    Fintype.card C ≤ 4^n ∧ Regular μ A c ε ∧
    (∀ i j, 0 ≤ density μ A c i j ∧ density μ A c i j ≤ 1) ∧
    rectangle μ (step μ A c) univ univ = rectangle μ A univ univ ∧
    ((∀ x y, A x y = A y x) → ∀ i j, density μ A c i j = density μ A c j i)

end Ramsey.CorePartition
