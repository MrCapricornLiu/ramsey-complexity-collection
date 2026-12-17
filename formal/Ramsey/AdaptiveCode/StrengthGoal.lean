module
public import Ramsey.AdaptiveCode.ViewGoal
public import Ramsey.AdaptiveCode.PcrGoal

/-! # Common dictionaries, scalar feature degree and the unary PCR tradeoff -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {V : Type} [Fintype V] {k : ℕ}

abbrev ceilingRows (ε : ℝ) (k : ℕ) := ⌈rate ε*k⌉₊
abbrev budgetErrors (ε : ℝ) (N : ℕ) := ⌊(N:ℝ)^(1-ε)⌋₊
abbrev budgetTerms (ε : ℝ) (N k : ℕ) := (N:ℝ)^(rate ε^2*(k:ℝ))

def ProductBound (K : Family (Fin k) V) (ε : ℝ) : Prop :=
  ∀ (F C : Type) [Field F] [Fintype C] (W : Fin k → Submodule F (V → F))
    (D : C → Fin k → V → F),
    (∀ i, (Module.finrank F (W i) : ℝ) ≤ (Fintype.card V:ℝ)^(rate ε)) →
    (∀ c, Approx W (budgetErrors ε (Fintype.card V)) (ceilingRows ε k) (D c)) →
    Derive K D 1 → budgetTerms ε (Fintype.card V) k < (Fintype.card C:ℝ)

/-- Unrestricted feature index type. The cost is formal degree and is
charged only at the old lines of multiplication steps. -/
def DegreeBound (K : Family (Fin k) V) (ε : ℝ) : Prop :=
  ∀ (F ξ : Type) [Field F] (z : Fin k → ξ → V → F) (d : ℕ),
    (∀ i, (Module.finrank F (featureSpace (z i) d) : ℝ) ≤ (Fintype.card V:ℝ)^(rate ε)) →
    ¬ Polynomial K z (ceilingRows ε k * (d+1)) 1

def ShortBound (K : Family (Fin k) V) (ε : ℝ) (C L m : ℕ) : Prop :=
  ∀ (F ξ : Type) [Field F] [Fintype ξ] (z : Fin k → ξ → V → F),
    Fintype.card ξ ≤ C*m → ¬ Polynomial K z (ceilingRows ε k * (m/L+1)) 1

def PcrBound (K : Family (Fin k) V) (ε : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (C : Finset (PcrExp (Fin k) V)), PcrRefutation F K C →
    budgetTerms ε (Fintype.card V) k < (C.card:ℝ) ∨
    ∃ c ∈ C, ceilingRows ε k ≤ #{i | big (budgetErrors ε (Fintype.card V)) c i}

def StrengthGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ C : ℕ, ∃ L : ℕ, 0 < L ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [LinearOrder V], Fintype.card V = 2^m →
    Unary.probability (V := V) (1/2) (fun R =>
      ¬ Across R ε (3*m) (fun K =>
        ProductBound K ε ∧ DegreeBound K ε ∧ ShortBound K ε C L m ∧ PcrBound K ε)) ≤
      2 / (2:ℝ)^m

end Ramsey.AdaptiveCode
