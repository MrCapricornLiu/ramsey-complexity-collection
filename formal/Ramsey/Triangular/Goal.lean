module
public import Ramsey.Guards.Independent

/-! # A single absolute loss for all numbers of colours -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

/-- Only values on unordered two-element subsets are used. -/
def Avoids (t l n : ℕ) : Prop :=
  ∃ c : Finset (Fin n) → Fin l, ∀ S : Finset (Fin n), S.card = t →
    ∀ a, ∃ e ∈ S.powersetCard 2, c e ≠ a

def bound (t l : ℕ) (A : ℝ) : ℝ :=
  (t:ℝ) / Real.exp 1 *
    (2:ℝ)^(((l:ℝ)-1)*(((t:ℝ)+1)/2-A*(Real.logb 2 t)^2/t))

/-- Thus R_l(t) is strictly larger than the displayed bound. The threshold
in t and the constant A are independent of l. -/
def Goal : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop, ∀ l : ℕ, 3 ≤ l →
    ∃ n : ℕ, bound t l A ≤ (n:ℝ) ∧ Avoids t l n

end Ramsey.Triangular
