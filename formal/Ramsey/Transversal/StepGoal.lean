module
public import Ramsey.Transversal.Patch

/-! # Inductive interface for a partial assignment -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

variable {I V : Type} [Fintype I] [Fintype V]

/-- Accumulated drift allowance. -/
def slack (S : Finset I) (ρ : ℝ) :=
  ((Fintype.card I:ℝ) - S.card)*ρ

/-- The invariant need only hold for as yet unassigned positions. -/
structure Stable (D : I → I → V → V → Prop) (m κ ρ U : ℝ)
    (S : Finset I) (w : I → V → ℝ) (s : I → ℝ) : Prop where
  box : ∀ j ∈ S, within U (w j)
  upper : ∀ j ∈ S, mass (w j) ≤ 1 + slack S ρ
  loss : ∀ j ∈ S, entropy κ (w j) ≤ 1/m + s j + 3*slack S ρ
  mixed : ∀ j ∈ S, ∀ l ∈ S, j ≠ l →
    pair (D j l) (w j) (w l) ≤ density (D j l) + slack S ρ

def StepGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V] [DecidableEq I]
    (D : I → I → V → V → Prop) {K : ℕ} {m κ η δ ρ U : ℝ},
    Control (Fintype.card V) (Fintype.card I) K m κ δ ρ U →
    (∀ i j x y, D i j x y ↔ D j i y x) → (∀ i j, i ≠ j → CanFill (D i j) K δ) →
    ∀ P : Plan (charges D m) κ η,
    Stable D m κ ρ U univ (startWeights I V) (fun _ => 0) ∧
    ∀ (S : Finset I) (w : I → V → ℝ) (s : I → ℝ) (i : I), i ∈ S →
      Stable D m κ ρ U S w s → (∀ j ∈ S, s j ≤ 1 - P.F j - κ/4) →
      ∃ (p : V → ℝ) (w' : V → I → V → ℝ) (Y : V → I → ℝ) (bad : V → Prop),
        Dist K p ∧ price p ≤ (1 - P.F i)*log (Fintype.card V) ∧
        (∀ x, 0 < p x → ∀ y, Active D (S.erase i) (w' x) y →
          Active D S w (Function.update y i x)) ∧
        (∀ j ∈ S.erase i, ∀ x, 0 ≤ Y x j ∧ Y x j ≤ 4/m) ∧
        (∀ j ∈ S.erase i, av p (fun x => Y x j) ≤
          charges D m j i/P.F i + surcharge (Fintype.card I) m κ δ ρ) ∧
        av p (fun x => flag (bad x)) ≤ 32*(Fintype.card I:ℝ)^2*δ/ρ ∧
        ∀ x, ¬bad x → Stable D m κ ρ U (S.erase i) (w' x) (fun j => s j + Y x j)

end Ramsey.Transversal
