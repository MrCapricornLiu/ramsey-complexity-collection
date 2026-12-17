module
public import Ramsey.CliqueLift.Goal

/-! # Two fixed-clique targets for all sufficiently many colours -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueScale

def scale (k : ℕ) : ℝ := ((k:ℝ) / (Real.log k)^3) ^ ((27:ℝ)⁻¹)

def Wins (k q r : ℕ) (c : ℝ) : Prop :=
  ∃ N : ℕ, (c * scale k ^ r)^k ≤ (N:ℝ) ∧ CliqueLift.Unlabelled k q N

/-- For each sufficiently large integer k there are k-colourings
avoiding K₄ and K₆ at the corresponding sizes. -/
def Goal : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, Wins k 3 12 c ∧ Wins k 5 19 c

end Ramsey.CliqueScale
