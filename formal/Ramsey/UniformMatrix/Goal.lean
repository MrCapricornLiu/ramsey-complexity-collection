module
public import Ramsey.GraphModel

/-! # Uniform integral compensation of deleted edges on small rectangles -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {V : Type}

/-- Both masks are on ordered pairs. Neither mask may use a diagonal entry.
The tests can overlap, and the two orientations can be deleted independently. -/
def Compensates (g : BitsGraph V) (c : Bool) (L ρ : ℝ) : Prop :=
  ∀ R : V → V → Prop, (∀ x y, R x y → x ≠ y ∧ edge g x y ≠ c) →
    ∃ M : V → V → Prop, (∀ x y, M x y → x ≠ y ∧ edge g x y = c) ∧
      ∀ B C : Finset V, L ≤ (B.card : ℝ) → L ≤ (C.card : ℝ) →
        |𝔼 x ∈ B, 𝔼 y ∈ C, (flag (M x y) - flag (R x y))| ≤ ρ

/-- One event for both colors, every deletion, and every large rectangle.
The same polynomial rate bounds the failure probability and the discrepancy. -/
def Goal : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (V : Type) [Fintype V], Fintype.card V = n →
      (𝔼 g : BitsGraph V, flag
        (¬ ∀ c, Compensates g c ((n:ℝ)^a) ((n:ℝ)^(-a/8)))) ≤ (n:ℝ)^(-a/8)

end Ramsey.UniformMatrix
