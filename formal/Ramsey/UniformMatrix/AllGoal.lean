module
public import Ramsey.UniformMatrix.Goal

/-! # One compensation for every scale above a prescribed lower endpoint -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {V : Type}

def AllScales (g : BitsGraph V) (c : Bool) (n : ℕ) (a : ℝ) : Prop :=
  ∀ R : V → V → Prop, (∀ x y, R x y → x ≠ y ∧ edge g x y ≠ c) →
    ∃ M : V → V → Prop, (∀ x y, M x y → x ≠ y ∧ edge g x y = c) ∧
      ∀ b : ℝ, a ≤ b → ∀ B C : Finset V, (n:ℝ)^b ≤ (B.card : ℝ) →
        (n:ℝ)^b ≤ (C.card : ℝ) →
        |𝔼 x ∈ B, 𝔼 y ∈ C, (flag (M x y) - flag (R x y))| ≤ (n:ℝ)^(-b/8)

/-- The compensation precedes the choice of the (possibly graph-dependent) scale. -/
def AllGoal : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (V : Type) [Fintype V], Fintype.card V = n →
      (𝔼 g : BitsGraph V, flag (¬ ∀ c, AllScales g c n a)) ≤ (n:ℝ)^(-a/8)

end Ramsey.UniformMatrix
