module
public import Ramsey.AdaptiveCode.WeightedGoal
public import Ramsey.AdaptiveCode.Proof

/-! # Total degree on a grid with arbitrary row filtrations -/
@[expose] public section
noncomputable section
open Module Finset
namespace Ramsey.AdaptiveCode

variable {ι X F : Type} [Field F] [Fintype ι]

/-- No choice of polynomial coordinates is required for a grid. -/
def gridLevel (A : ι → Filtration F X) (d : ℕ) : Submodule F (Arr ι X F) :=
  Submodule.span F {f | ∃ (a : ι → ℕ) (g : ι → X → F),
    (∑ i, a i) ≤ d ∧ (∀ i, g i ∈ (A i).V (a i)) ∧ f = tensor g}

/-- Remove one row of high degree before estimating dimensions.
The subspace I can be any subspace disjoint from the low box. -/
def TensorGoal : Prop :=
  ∀ {ι X F : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype X]
    (A : ι → Filtration F X) (U : Submodule F (X → F)) (I : Submodule F (Arr ι X F))
    (d w t : ℕ) (z : ℝ),
    (∀ i, (A i).V (d*w) ≤ U) →
    Disjoint I (boxSpace U ∅) → 0 ≤ z →
    (Fintype.card ι:ℝ) * Fintype.card X * z^d ≤ 1/2 →
    weight t z (fun j => finrank F (gridLevel A (j*w))) / 2 ≤
      weight t z (fun j => qr (gridLevel A (j*w)) I)

end Ramsey.AdaptiveCode
