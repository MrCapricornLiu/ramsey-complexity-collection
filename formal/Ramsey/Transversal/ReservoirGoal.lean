module
public import Ramsey.Transversal.FillGoal

/-! # A reservoir uniformly tested on all pairs of sublists -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.Transversal

variable {V : Type}

def reservoir (g : BitsGraph V) (c : Bool) (x y : V) : Prop :=
  x ≠ y ∧ edge g x y = c

def failure (n K T : ℕ) (δ : ℝ) : ℝ :=
  2 * ((n:ℝ)^(2*K)) * (2:ℝ)^(2*K*T) * Real.exp (-(δ^2*(K:ℝ)^2/2048))

def ReservoirGoal : Prop :=
  ∀ (V : Type) [Fintype V] {K T : ℕ} {δ : ℝ}, 1 ≤ K → 2*K ≤ Fintype.card V →
    1 ≤ T → 0 < δ → 16 ≤ δ*K →
    (𝔼 g : BitsGraph V, flag (¬ ∀ c, UniformTests (reservoir g c) K T δ)) ≤
      failure (Fintype.card V) K T δ

end Ramsey.Transversal
