module
public import Ramsey.AdaptiveCode.SchemeGoal

/-! # Size of the uniformity bound for exponentially many trials -/
@[expose] public section
noncomputable section
namespace Ramsey.AdaptiveCode

/-- The cost of enumerating embeddings fits below the number of trials.
The same estimate absorbs a union bound over at most (2^m)^Z choices. -/
def BudgetGoal : Prop :=
  ∀ {ι T J X σ : Type} [Fintype ι] [Fintype T] [Fintype J] [Fintype X] [Fintype σ]
    [DecidableEq ι] [DecidableEq J] [DecidableEq X] {r k : ℕ},
    16 ≤ r → k ≤ 2 ^ r → Fintype.card σ ≤ 2 ^ (1026 * r) →
    Fintype.card ι = k → Fintype.card X = 2 ^ (256 * r) →
    Fintype.card J = 2 * 2 ^ (256 * r) →
    Fintype.card T = 2 ^ (704 * r) * 2 ^ (704 * r) →
    schemeBudget ι T J X σ ≤ 2 ^ (1360 * r) ∧
    ∀ {m Z : ℕ}, m ≤ 2 ^ r → Z ≤ 2 ^ (1024 * r) →
      ((2 ^ m : ℕ) : ℝ) ^ Z *
        (2 * (2 : ℝ) ^ schemeBudget ι T J X σ * (1/2 : ℝ) ^ (Fintype.card T / 2)) ≤
          1 / ((2 ^ m : ℕ) : ℝ)

end Ramsey.AdaptiveCode
