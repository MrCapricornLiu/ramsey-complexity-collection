module
public import Ramsey.CellDag.Demand

/-! # Rectangles for all membership patterns in a short segment -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

def rate (p : ℕ) := if p = 1 then 8000 else 6400
def choices (w p : ℕ) := 2^(98*w*p)

def Covers (w : ℕ) : Prop :=
  ∀ p : ℕ, p = 1 ∨ p = 2 → ∀ (I : Type) [Fintype I], Fintype.card I ≤ 300*w →
    ∃ A : Fin (choices w p) → I → Fin 10000,
    ∀ S : I → Finset (Fin 10000), (∀ i, rate p ≤ (S i).card) →
      ∃ j, ∀ i, A j i ∈ S i

def CoverGoal : Prop := ∃ w : ℕ, 0 < w ∧ Covers w

end Ramsey.CellDag
