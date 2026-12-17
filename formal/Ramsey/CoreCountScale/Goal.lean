module
public import Ramsey.CoreMix.Goal
public import Ramsey.ReserveJanson.ScaleGoal

/-! # Number of small predecessor sets -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Filter
namespace Ramsey.CoreCountScale

open CoreMix ReserveJanson

def CountGoal : Prop :=
  ∀ σ : ℝ, 0 < σ → σ ≤ 1/8 → ∃ τ : ℝ, 0 < τ ∧ τ ≤ σ ∧
    ∀ᶠ m : ℕ in atTop, (Count (Fin (3*m)) (cutoff m τ) : ℝ) ≤ (2:ℝ)^((σ/4)*m)

end Ramsey.CoreCountScale
