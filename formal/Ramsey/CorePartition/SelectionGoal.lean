module
public import Ramsey.CorePartition.GraphGoal

/-! # Splitting position types and reserving entire pairs of groups -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

def GroupingGoal : Prop :=
  ∀ {I C : Type} [Fintype I] [Nonempty I] (t : I → C) {n : ℕ}, 0 < n →
    ∃ g : I → C × Fin n, (∀ i, (g i).1 = t i) ∧
      ∀ i, (𝔼 j, flag (g i = g j)) ≤ 1/(n:ℝ) + 1/(Fintype.card I : ℝ)

/-- The two residuals need only agree on the support and on pairs of
different groups. This allows diagonal deletion without changing the
initial regularity problem. -/
def SelectionGoal : Prop :=
  ∀ {I V G : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype G]
    {p : I → V → ℝ} {A B : Table I V} {g : I → G} {R : G → G → ℝ}
    {D : I → I → ℝ} {δ ω ν : ℝ},
    ProductLaw p → Template A → Kernel D → (∀ i j, D i j ≤ 1) →
    (∀ a b, R a b = R b a) → (∀ a b, 0 ≤ R a b) → (∀ a b, R a b ≤ 1) →
    (∀ i j, g i ≠ g j → R (g i) (g j) = D i j) →
    (∀ i, (𝔼 j, flag (g i = g j)) ≤ ω) →
    (∀ i j u v, |B i j u v| ≤ 1) →
    (∀ i j, g i ≠ g j → ∀ u v, p i u ≠ 0 → p j v ≠ 0 →
      B i j u v = rest A D (plan D) i j u v) →
    mixedC4 p B ≤ δ → 0 < ν → δ + 36*ω ≤ ν → δ + 36*ω < 16*ν^4 →
    ∃ E : G → G → Prop, (∀ a, ¬ E a a) ∧ (∀ a b, E a b ↔ E b a) ∧
      (∀ S, |mass (reserved g E) S - mass (plan D) S| ≤ ν*(Fintype.card I : ℝ)^2) ∧
      (∀ S, |mass (price D (reserved g E)) S - mass (plan D) S| ≤ ν*(Fintype.card I : ℝ)^2) ∧
      mixedC4 p (rest A D (reserved g E)) ≤ ν

end Ramsey.CorePartition
