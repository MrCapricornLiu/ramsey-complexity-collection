module
public import Ramsey.ReserveJanson.BucketGoal

/-! # A cheap covering family for a single selector -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

def Thin {V : Type} [Fintype V] (m : ℕ) (ε : ℝ) (E : V → V → Bool) : Prop :=
  ∃ (c : Bool) (R : Forbidden (3*m) V), Opposite E c R ∧ Covers R ∧
    volume R ≤ (1 - ε) * (m : ℝ)^2 * ((2 : ℝ)^m)^2

/-- The probabilistic input used for the lower bound on the minimum. -/
def ThinGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    (𝔼 g : BitsGraph (Fin m → Bool), flag (Thin m ε (edge g))) ≤ δ

end Ramsey.ReserveJanson
