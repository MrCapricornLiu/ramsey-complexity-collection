module
public import Ramsey.CoreFlow.DrawGoal
public import Ramsey.CoreLocal.Goal

/-! # Asymptotic losses for the forward drawing procedure -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreDrawScale

open CoreFlow CoreLocal Filter Topology

def tol (m : ℕ) : ℝ := 1 / (m:ℝ)^5

def ToleranceGoal : Prop :=
  (∀ᶠ m : ℕ in atTop, 0 < tol m ∧ tol m ≤ 1/2) ∧
  Tendsto (fun m : ℕ => factor (tol m) ^ ((3*m)^2)) atTop (𝓝 1) ∧
  Tendsto (fun m : ℕ => growth (3*m) (factor (tol m))) atTop (𝓝 1) ∧
  Tendsto (fun m : ℕ => factor (tol m) ^ (3*m)) atTop (𝓝 1)

def Goal : Prop :=
  ∀ (L M c : ℝ), 0 ≤ M → M < L → 0 < c →
    ∃ θ : ℝ, 0 ≤ θ ∧ ∀ ε : ℕ → ℝ,
      (∀ᶠ m : ℕ in atTop, 0 ≤ ε m ∧ ε m ≤ (2:ℝ)^(-c*(m:ℝ))) →
      Tendsto (fun m : ℕ => deficit (3*m) θ (tol m) (ε m) (L*m) (M*m)) atTop (𝓝 0)

end Ramsey.CoreDrawScale
