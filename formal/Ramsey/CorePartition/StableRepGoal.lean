module
public import Ramsey.CorePartition.StableGoal

/-! # Finite representative selection with a simultaneous row estimate -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

def rowLoss (k C : ℕ) (η s : ℝ) : ℝ :=
  (k:ℝ) * (3 * Real.sqrt k + 1) +
    (k:ℝ)^2 * (6*η + 12/(k:ℝ) + (k:ℝ)*C*s)

def StableRepresentativesGoal : Prop :=
  ∀ {I V C : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype C]
    {p : I → V → ℝ} {A : Table I V} {c : I × V → C} {η δ s : ℝ},
    ProductLaw p → Template A → Regular (mixedWeight p) (mixedKernel A) c η →
    0 < δ → δ < 1 → 0 < s →
    rowLoss (Fintype.card I) (Fintype.card C) η s ≤ δ*(Fintype.card I : ℝ)^2 →
    ∀ d : I → ℝ,
    let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
    ∃ r : I → V, (∀ i, s ≤ volume p c i (c (i,r i))) ∧
      Stable δ p A d (typed c r J) ∧ mixedC4 (selected p c r) (residual A c J) ≤ δ

end Ramsey.CorePartition
