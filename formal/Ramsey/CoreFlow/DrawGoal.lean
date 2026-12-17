module
public import Ramsey.CoreFlow.Goal

/-! # A finite form of the forward sampling estimate -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type}

/-- A live cell has multiplier 1 or 2. Exactly the cells of multiplier 2
are marked. Diagonal here refers to a repeated *position*. -/
structure Integral (W B : Table I V) : Prop where
  wt : Matrix W
  symm : ∀ i j u v, B i j u v = B j i v u
  cell : ∀ i j u v, (W i j u v = 0 ∧ B i j u v = 0) ∨
    (W i j u v = 1 ∧ B i j u v = 0) ∨ (W i j u v = 2 ∧ B i j u v = 1)

def mark (W B : Table I V) (h j : I) (u v : V) : ℝ := W h j u v * B h j u v

def before (π : I → ℕ) (T : Finset I) (j : I) :=
  T.filter fun h => π h < π j

def initial [Fintype I] [Fintype V] (W B : Table I V) (p : I → V → ℝ) (π : I → ℕ)
    (j : I) (v : V) :=
  ∑ h ∈ before π univ j, ∑ u, p h u * mark W B h j u v

def tilt (θ : ℝ) := Real.exp θ - 1

def drift (n : ℕ) (θ ε : ℝ) : ℝ :=
  n * (1 + (1 + 4*(n:ℝ)*tilt θ) * Real.exp (θ + 4*(n:ℝ)*tilt θ)) * ε

def factor (τ : ℝ) := 1 + 2 * τ

def swell (n : ℕ) (θ τ : ℝ) : ℝ :=
  factor τ * Real.exp (4*(n:ℝ)*tilt θ*(factor τ - 1))

def deficit (n : ℕ) (θ τ ε L M : ℝ) : ℝ :=
  n * (swell n θ τ)^n *
    (n * Real.exp (tilt θ * M - θ * L) + n * drift n θ ε) / τ

def DrawGoal : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [Nonempty V]
    (W B : Table I V) (k η D θ τ L M H : ℝ),
    Integral W B → 0 ≤ k → 0 ≤ η → 0 ≤ D → CutAll W k η D →
    0 ≤ θ → 0 < τ → τ ≤ 1/2 → 0 ≤ L → 0 ≤ H →
    H * (factor τ)^Fintype.card I * (2:ℝ)^L ≤ k →
    ∀ (p : I → V → ℝ) (π : I → ℕ), Injective π →
      (∀ i, Dist (p i) H) →
      (∀ j v, 0 < p j v → initial W B p π j v ≤ M) →
      ∃ (x : I → V) (w : (I → V) → ℝ), Flow W k (factor τ) univ x p w ∧
        1 - deficit (Fintype.card I) θ τ (η + D*k) L M ≤ ∑ z, w z ∧
        ∀ z, w z ≠ 0 → ∀ i, load (sample B z) (before π univ i) i ≤ L

end Ramsey.CoreFlow
