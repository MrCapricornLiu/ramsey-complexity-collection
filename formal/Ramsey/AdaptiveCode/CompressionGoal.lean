module
public import Ramsey.Sampling

/-! # Counting adaptive tests uniformly over coefficient fields -/
@[expose] public section
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

/-- A triangular family of integer polynomials, with a field and evaluation
point selected separately for each member. -/
def Separates {σ : Type} {p : ℕ} (f : Fin p → MvPolynomial σ ℤ) : Prop :=
  ∀ i, ∃ (F : Type) (_ : Field F) (x : σ → F), eval₂ (Int.castRingHom F) x (f i) ≠ 0 ∧
    ∀ j, i < j → eval₂ (Int.castRingHom F) x (f j) = 0

def PatternGoal : Prop :=
  ∀ (σ : Type) [Fintype σ] (p d B : ℕ) (f : Fin p → MvPolynomial σ ℤ),
    Separates f → (∀ i, (f i).totalDegree ≤ d) → (∀ i a, ((f i).coeff a).natAbs ≤ B) →
    2^p ≤ (2*p*B+1)^((d+1)^Fintype.card σ)

/-- Each member of a class of tests takes a binary decision at each coordinate.
The class can range over fields and parameter matrices, and need not be finite.
Bad x i u means input u fails the test labeled by x at coordinate i. -/
def PatternLimit {Γ : Type 1} {ι Ω : Type} (Bad : Γ → ι → Ω → Prop) (P : ℕ) : Prop :=
  ∀ a b : ι → Ω, ∃ C : Finset (ι → Bool × Bool), C.card ≤ P ∧
    ∀ x, (fun i => (decide (Bad x i (a i)),decide (Bad x i (b i)))) ∈ C

def ExchangeGoal : Prop :=
  ∀ (Γ : Type 1) (ι Ω : Type) [Fintype ι] [Fintype Ω] [Nonempty Ω]
    (Bad : Γ → ι → Ω → Prop) (P : ℕ), PatternLimit Bad P →
    (∀ x i, (𝔼 u : Ω, flag (Bad x i u)) ≤ 1/4) →
    (𝔼 a : ι → Ω, flag (∃ x, ∀ i, Bad x i (a i))) ≤
      2*(P:ℝ)*(1/2:ℝ)^(Fintype.card ι / 2)

end Ramsey.AdaptiveCode
