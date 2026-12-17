module
public import Ramsey.Transversal.SamplingGoal
public import Ramsey.Transversal.ReservoirGoal

/-! # Numerical choice for large label sets -/
@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.Transversal

abbrev bits (n : ℕ) := log n / log 2

def threshold (η : ℝ) := min η (1/2) * (1 - min η (1/2)) / 2

structure Enough (n k K T : ℕ) (η c L κ u δ ρ U : ℝ) : Prop where
  ctrl : Control n k K (bits n) κ δ ρ U
  room : 2*K ≤ n
  tests : 1 ≤ T
  accuracy : 2 < (T:ℝ)*δ^2
  large : 16 ≤ δ*K
  limits : 1 < L ∧ 0 < u ∧ 1/L + L*(2*c) + 4*κ < 1
  tilt : k * exp (-(κ^3*bits n/64)) + (1 - 1/L)/u < 1
  law : failure n K T δ ≤ 1/(n:ℝ)
  count : ∀ z : ℕ, (1-u-defect k (bits n) κ δ ρ)*k*log n ≤ log ((z:ℝ)+1) →
    (n:ℝ)^((1-η)*(k:ℝ)) ≤ (z:ℝ)

def AsymptoticGoal : Prop :=
  ∀ η c : ℝ, 0 < η → η < 1 → 0 ≤ c → c < threshold η →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (K T : ℕ) (L κ u δ ρ U : ℝ), ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (n:ℝ)^b →
        Enough n k K T η c L κ u δ ρ U

end Ramsey.Transversal
