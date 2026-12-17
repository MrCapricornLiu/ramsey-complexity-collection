module
public import Ramsey.CorePartition.Goal

/-! # Four uniformly sampled positions and their group labels -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition


def Distinct4 {I : Type} (i j l r : I) : Prop :=
  i ≠ j ∧ i ≠ l ∧ i ≠ r ∧ j ≠ l ∧ j ≠ r ∧ l ≠ r

def CollisionGoal : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I],
    (𝔼 i : I, 𝔼 j : I, 𝔼 l : I, 𝔼 r : I, flag (¬ Distinct4 i j l r)) ≤
      6 / (Fintype.card I : ℝ)

def GroupCollisionGoal : Prop :=
  ∀ {I G : Type} [Fintype I] [Nonempty I] {g : I → G} {ω : ℝ},
    (∀ i, (𝔼 j, flag (g i = g j)) ≤ ω) →
    (𝔼 i, 𝔼 j, 𝔼 l, 𝔼 r, flag (¬ Distinct4 (g i) (g j) (g l) (g r))) ≤ 6*ω

end Ramsey.CorePartition
