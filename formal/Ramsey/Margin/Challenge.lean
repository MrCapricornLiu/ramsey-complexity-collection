module
public import Ramsey.Implant.Optimum
public import Ramsey.Scale.Challenge

/-! # How many edits beyond the minimum can a prescribed test tolerate? -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
set_option synthInstance.maxSize 1024


/-- The extra changes may take place anywhere in the graph. We assert
stability of the fixed test, with no constraint on long homogeneous sets. -/
def WidthGoal : Prop :=
  ∀ m a b n : ℕ, 1024 ≤ b → m = 8*b → 2048*b*(b+1)*n ≤ Scale.scale b →
  ∀ (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a), Injective p →
  ∀ (i : Positions m) (J : Finset (Positions m)), i ∉ J → J.card+1 = b/8 →
  ∀ z : Vert b,
    let P := embedLabel e p
    (𝔼 g : RG m, flag (¬ ∀ A : Finset (Vert b), ∀ h : RG m,
      requested P i J z h A → edgeCost g h (↑(price P i J z g A + n : ℕ)) →
      ∀ (F : Type) [Field F], Tested F e p h ↔ Spectrum.Determines (rm F (b/32)) (A : Set (Vert b)))) ≤
        Real.exp (-(Scale.exponent b / 8))

/-- A single host allows an attack for every target set. Even the attacked
graph has no homogeneous set of the forbidden size. -/
def AttackGoal : Prop :=
  ∀ (m a b : ℕ) (u : ℝ), 1024 ≤ b → m = 8*b → 0 ≤ u → u ≤ 1/2 →
  ∀ (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a), Injective p →
  ∀ (i : Positions m) (J : Finset (Positions m)), i ∉ J → J.card+1 = b/8 →
  ∀ z : Vert b,
    let P := embedLabel e p
    (𝔼 g : RG m, flag (¬ ∀ A : Finset (Vert b), ∃ h : RG m,
      requested P i J z h A ∧
      edgeCost g h (price P i J z g A + (J.card.choose 2:ℝ) + (1+3*u)*(2*Scale.scale b)) ∧
      (¬ RamseyBad (Positions m) h) ∧ (∀ (F : Type) [Field F], ¬ Tested F e p h))) ≤
        (1/2:ℝ)^m + Real.exp (-(u^2*(2*Scale.scale b)))

end Ramsey.Margin
