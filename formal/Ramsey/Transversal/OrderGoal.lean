module
public import Mathlib

/-! # Ordering a weighted graph under induced density constraints -/
@[expose] public section
noncomputable section
open Finset
namespace Ramsey.Transversal

variable {I : Type} [Fintype I]

/-- A written priority may have ties. A larger one is processed first. -/
structure Plan (b : I → I → ℝ) (κ η : ℝ) where
  priority : I → ℕ
  F : I → ℝ
  lo : ∀ i, κ ≤ F i
  hi : ∀ i, F i ≤ 1
  cost : (∑ i, (1 - F i)) ≤ η * Fintype.card I
  incoming : ∀ i, (∑ j, if priority i ≤ priority j then b i j / F j else 0) ≤
    1 - F i - κ/2

/-- We count each unordered edge twice in the hypothesis. -/
def Budget (b : I → I → ℝ) (β : ℝ) : Prop :=
  ∀ S : Finset I, (∑ i ∈ S, ∑ j ∈ S, b i j) ≤ 2 * β * S.card

def OrderGoal : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (b : I → I → ℝ) (m β L κ η : ℝ),
    (∀ i, b i i = 0) → (∀ i j, b i j = b j i) →
    (∀ i j, 0 ≤ b i j ∧ b i j ≤ 2/m) → Budget b β →
    1 ≤ m → 0 ≤ β → 1 < L → 0 < κ → κ ≤ 1 → 0 < η →
    1/L + L*β + 4*κ < 1 →
    Fintype.card I * Real.exp (-(κ^3*m/64)) + (1 - 1/L)/η < 1 →
    Nonempty (Plan b κ η)

end Ramsey.Transversal
