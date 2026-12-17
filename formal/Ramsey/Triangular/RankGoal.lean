module
public import Ramsey.Triangular.Model

/-! # Uniform finite estimates for the random ordered layers -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards

/-- Shared absolute threshold for all vertex sets and numbers of layers.
The number of layers r can grow arbitrarily fast with t. -/
structure RankBounds (t : ℕ) (D : ℝ) : Prop where
  tail : ∀ (r : ℕ), 2 ≤ r → ∀ (I : Type) [Fintype I] [LinearOrder I]
    (S : Finset I), S.card = t →
    (𝔼 x : Labels I t r, mark (free x S ∧ ¬ regular x S)) ≤
      two (-(r:ℝ) * edges t - 12*r*t)
  mass : ∀ (r : ℕ), 2 ≤ r → ∀ (I : Type) [Fintype I] [LinearOrder I]
    (S : Finset I), S.card = t →
    (𝔼 x : Labels I t r, weight S x) ≤ two (D*r*(bits t)^2)
  small : ∀ (r : ℕ), 2 ≤ r → ∀ (I : Type) [Fintype I] [LinearOrder I]
    (S J : Finset I) (x : Labels I t r), S.card = t → J ⊆ S →
    condAvg J x (fun y => mark (free y S)) ≤
      two (-(r:ℝ) * edges t + t * (Z x J : ℝ) +
        D*r*((J.card:ℝ)^2 + (bits t)^2))
  large : ∀ (r : ℕ), 2 ≤ r → ∀ (I : Type) [Fintype I] [LinearOrder I]
    (S J : Finset I) (x : Labels I t r), S.card = t → J ⊆ S →
    condAvg J x (fun y => mark (free y S ∧ regular y S)) ≤
      two (-(r:ℝ) * edges t + r * edges J.card +
        64*r*((t:ℝ)-J.card)*Real.sqrt t)
  three : ∀ (I : Type) [Fintype I] [LinearOrder I]
    (S J e : Finset I) (x : Labels I t 1), S.card = t → J ⊆ S →
    e ⊆ J → e.card = 2 → g x e = 0 →
    condAvg J x (fun y => mark (free y S)) ≤
      two (-edges t + ((J.card:ℝ)-2)*t - (J.card:ℝ)^2/2 +
        3*J.card/2 + D*(bits t)^2)

def RankGoal : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℕ in atTop, RankBounds t D

end Ramsey.Triangular
