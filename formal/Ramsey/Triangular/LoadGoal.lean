module
public import Ramsey.Triangular.Model

/-! # Completion from local conditional bounds on growing sequences -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards

abbrev Site (n : ℕ) := Finset (Fin n)
abbrev Paint (n : ℕ) := Site n → Bool

def pairs {n : ℕ} (S : Site n) : Finset (Site n) := S.powersetCard 2

/-- Global choices can depend on every label. Only the set of deleted
vertices is also allowed to depend on the preliminary red-blue colours. -/
structure Plan (t r n : ℕ) where
  expo : Labels (Fin n) t r → Finset (Site n)
  drop : Labels (Fin n) t r → Paint n → Site n
  error : Labels (Fin n) t r → Site n → Prop
  test : Site n → Site n → Site n → Labels (Fin n) t r → Prop
  cost : ℕ → ℝ

variable {t r n : ℕ}

def growth (t n k : ℕ) : ℝ :=
  ((t^2+2).choose (k-2) : ℝ) * (n.choose (t-k) : ℝ)

structure Admissible (P : Plan t r n) : Prop where
  deletion :
    (𝔼 x, 𝔼 y, ((P.drop x y).card : ℝ)) ≤ (n:ℝ) / (t:ℝ)^3
  rare :
    ((∑ S ∈ univ.powersetCard t, 𝔼 x, mark (P.error x S)) : ℝ) *
      two (-edges t) ≤ 1 / (t:ℝ)^6
  cap : ∀ x y S, S.card = t → free x S → Disjoint S (P.drop x y) → ¬ P.error x S →
    (∃ c, ∀ e ∈ pairs S ∩ P.expo x, y e = c) →
    (((pairs S ∩ P.expo x).card : ℝ)) ≤ (t:ℝ)^2/4
  ordinary : ∀ x y S, S.card = t → free x S → Disjoint S (P.drop x y) → ¬ P.error x S →
    (∃ c, ∀ e ∈ pairs S ∩ P.expo x, y e = c) →
    ∀ e ∈ pairs S, e ∉ P.expo x → ∀ J, e ⊆ J → J ⊆ S → J.card < t →
      P.test S J e x ∧ (((pairs J ∩ P.expo x).card : ℝ)) ≤ P.cost J.card
  local_test : ∀ S J e x x', S.card = t → e ∈ pairs J → J ⊆ S → J.card < t → (∀ i ∈ S, x i = x' i) → P.test S J e x → P.test S J e x'
  step : ∀ S J e x, S.card = t → e ∈ pairs J → J ⊆ S → J.card < t →
    growth t n J.card * two (1 - edges t + P.cost J.card) *
      condAvg J x (fun z => mark (P.test S J e z)) ≤ two (-8*(r:ℝ) - 10*bits t)

def Finish (t r n : ℕ) : Prop :=
  ∃ (x : Labels (Fin n) t r) (U : Site n) (c : Paint n),
    (n:ℝ) * (1 - 1/(t:ℝ)^2) ≤ U.card ∧
    ∀ S ⊆ U, S.card = t → free x S → ∀ b, ∃ e ∈ pairs S, c e ≠ b

def LoadGoal : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ r n : ℕ, 1 ≤ r → t ≤ n →
    (n:ℝ) ≤ two (2*(r:ℝ)*t) → ∀ P : Plan t r n, Admissible P → Finish t r n

end Ramsey.Triangular
