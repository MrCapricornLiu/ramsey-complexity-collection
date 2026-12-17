module
public import Ramsey.AdaptiveCode.SumGoal
public import Ramsey.AdaptiveCode.PolynomialGoal

/-! # Semantic disjunctions of feature equations on the full grid -/
@[expose] public section
noncomputable section
open Module Finset Filter MvPolynomial
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {ι V F ξ : Type} [Field F]

/-- A line is false where every test is nonzero. Allow arbitrary sets of tests
and arbitrary sound inferences on assignments of vertices. -/
structure Equations (K : Family ι V) (z : ι → ξ → V → F) (a n : ℕ) where
  line : Fin n → Set (MvPolynomial (ι × ξ) F)
  deg : ∀ i, ∀ p ∈ line i, p.totalDegree ≤ a
  rule : ∀ i, violation K {x | ∀ p ∈ line i, read z p x ≠ 0} ∨
    ∃ j l, j < i ∧ l < i ∧ ∀ x, (∀ p ∈ line i, read z p x ≠ 0) →
      (∀ p ∈ line j, read z p x ≠ 0) ∨ (∀ p ∈ line l, read z p x ≠ 0)
  root : ∃ i, ∀ x, ∀ p ∈ line i, read z p x ≠ 0

/-- A term produces the indicator of the nonzero locus of a product. -/
def productIndicator [Fintype F] (z : ι → ξ → V → F)
    (L : List (MvPolynomial (ι × ξ) F)) : Arr ι V F :=
  fun x => read z L.prod x ^ (Fintype.card F - 1)

structure IndicatorProof [Fintype F] (K : Family ι V) (z : ι → ξ → V → F)
    (a s n : ℕ) where
  terms : Fin s → List (MvPolynomial (ι × ξ) F)
  deg : ∀ i, ∀ p ∈ terms i, p.totalDegree ≤ a
  line : Fin n → Arr ι V F
  shape : ∀ i, line i ∈ Submodule.span F (Set.range fun j => productIndicator z (terms j))
  rule : ∀ i, violation K {x | line i x ≠ 0} ∨
    ∃ j l, j < i ∧ l < i ∧ ∀ x, line i x ≠ 0 → line j x ≠ 0 ∨ line l x ≠ 0
  root : ∃ i, line i = 1

def EquationGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ C a Q : ℕ, 1 ≤ a → 1 ≤ Q →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ {V : Type} [Fintype V] [LinearOrder V],
    Fintype.card V = 2^m →
    Unary.probability (V := V) (1/2) (fun R =>
      ¬ Across R ε (3*m) (fun K =>
        ∀ (F ξ : Type) [Field F] [Fintype F] [Fintype ξ],
        Fintype.card F ≤ Q → Fintype.card ξ ≤ C*m → ∀ z : Fin (3*m) → ξ → V → F,
        (∀ {n : ℕ}, Equations K z a n → (2:ℝ)^(c*(m:ℝ)^2) ≤ n) ∧
        (∀ {s n : ℕ}, IndicatorProof K z a s n → (2:ℝ)^(c*(m:ℝ)^2) ≤ s))) ≤
      2 / (2:ℝ)^m

end Ramsey.AdaptiveCode
