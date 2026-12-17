module
public import Ramsey.AdaptiveCode.Grid
public import Ramsey.AdaptiveCode.WindowGoal

/-! # Simultaneous lower bounds on sums of indicators -/
@[expose] public section
noncomputable section
open Module Finset Filter
namespace Ramsey.AdaptiveCode

variable {V : Type} [Fintype V] {k : ℕ}

/-- Evaluations and cancellations are on the full grid of choices. -/
def SumBound (K : Family (Fin k) V) (ε c : ℝ) (m w Q D : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F ≤ Q →
    ∀ A : Fin k → Filtration F V,
    (∀ i, (finrank F ((A i).V D):ℝ) ≤ (Fintype.card V:ℝ)^(rate ε)) →
    ∀ {s n : ℕ}, SumDerivation (levels A w) (violation K) s n →
      (2:ℝ)^(c*(m:ℝ)^2) ≤ s

/-- Parameters may vary, subject only to the inequalities in Window. -/
def FiniteSumGoal : Prop :=
  ∀ {V : Type} [Fintype V] {k r d w t Q : ℕ} {z : ℝ}
    {K : Family (Fin k) V}, 1 ≤ r → View K r → Window k r Q d t z →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F ≤ Q →
    ∀ A : Fin k → Filtration F V,
    (∀ i, finrank F ((A i).V (d*w)) ≤ 2^r) →
    ∀ {s n : ℕ}, SumDerivation (levels A w) (violation K) s n →
      Real.exp (z*t/2) ≤ 4*(s:ℝ)

def SumGoal : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 → 0 < δ → ∀ w Q : ℕ, 1 ≤ w → 1 ≤ Q →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [LinearOrder V], Fintype.card V = 2^m →
    Unary.probability (V := V) (1/2) (fun R =>
      ¬ Across R ε (3*m) (fun K => SumBound K ε c m w Q ⌊δ*m⌋₊)) ≤ 2 / (2:ℝ)^m

end Ramsey.AdaptiveCode
