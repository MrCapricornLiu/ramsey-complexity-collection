module
public import Ramsey.CorePartition.RepGoal

/-! # Row stability under small multiplicative changes of the label law -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition
variable {I V : Type} [Fintype I] [Fintype V]

/-- Same-position terms are included, as they are in inputCost. -/
def degree (p : I → V → ℝ) (A : Table I V) (i : I) (u : V) : ℝ :=
  ∑ j, ∑ v, p j v * A i j u v

def avgDegree (p : I → V → ℝ) (A : Table I V) (i : I) : ℝ :=
  ∑ u, p i u * degree p A i u

def rowSpread (p : I → V → ℝ) (A : Table I V) : ℝ :=
  ∑ i, ∑ u, p i u * |degree p A i u - avgDegree p A i|

def RowImprovementGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] {p : I → V → ℝ} {A : Table I V} {θ : ℝ},
    ProductLaw p → Template A → 0 ≤ θ → θ ≤ 1/2 →
    ∃ q : I → V → ℝ, ProductLaw q ∧ (∀ i v, p i v/2 ≤ q i v ∧ q i v ≤ 2*p i v) ∧
      inputCost q A + θ/2 * rowSpread p A ≤ inputCost p A + θ^2 * inputCost p A

def RowStabilityGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] {p : I → V → ℝ} {A : Table I V} {ν m : ℝ},
    ProductLaw p → Template A → 0 < ν → ν ≤ 1/4 →
    inputCost p A ≤ (2+ν)*m^2 →
    (∀ q : I → V → ℝ, ProductLaw q → (∀ i v, p i v/2 ≤ q i v ∧ q i v ≤ 2*p i v) →
      (2-ν)*m^2 ≤ inputCost q A) →
    rowSpread p A ≤ 9 * Real.sqrt ν * m^2

end Ramsey.CoreLocal
