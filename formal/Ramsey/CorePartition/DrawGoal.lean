module
public import Ramsey.CorePartition.RepGoal

/-! # Four-cycle averages under a random change of each label law -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

/-- The mixing variable may be a representative or a permutation. For any
fixed seed shared by several positions the permutations remain independent. -/
def RandomLawGoal : Prop :=
  ∀ {I V X : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype X]
    {p : I → V → ℝ} {P : I → X → ℝ} {U : Table I V} (q : I → X → V → ℝ),
    ProductLaw p → ProductLaw P →
    (∀ z : I → X, ProductLaw (fun i => q i (z i))) →
    (∀ i v, (∑ x, P i x * q i x v) = p i v) →
    (∀ i j u v, |U i j u v| ≤ 1) →
    independent P (fun z => mixedC4 (fun i => q i (z i)) U) ≤
      mixedC4 p U + 12 / (Fintype.card I : ℝ)

end Ramsey.CorePartition
