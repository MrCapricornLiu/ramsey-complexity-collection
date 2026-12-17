module
public import Ramsey.Unary.Chance

/-! # A condition uniform over all small lists, for adaptive vertex orders -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary

variable {V : Type}

def common (R : V → V → Prop) (U W : Finset V) : Finset V :=
  U.filter fun v => ∀ u ∈ W, R v u

/-- For each pool of a vertices and each packing of t small external
sets, one of the sets has at least D common neighbors in the pool. -/
def Packed (R : V → V → Prop) (a t w D : ℕ) : Prop :=
  ∀ U : Finset V, U.card = a → ∀ W : Fin t → Finset V,
    (∀ i, (W i).card ≤ w) → (∀ i, Disjoint U (W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    ∃ i, D ≤ (common R U (W i)).card

/-- Edges incident to a retired vertex may be filled in. -/
def fill (R : V → V → Prop) (Z : Finset V) (v u : V) : Prop :=
  v ≠ u ∧ (v ∈ Z ∨ u ∈ Z ∨ R v u)

def packingLoss (n a t w D : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) + 1)^(a+w*t) *
    Real.exp ((t:ℝ) * ((D:ℝ) - (a:ℝ) * p^w / 2))

end Ramsey.Unary
