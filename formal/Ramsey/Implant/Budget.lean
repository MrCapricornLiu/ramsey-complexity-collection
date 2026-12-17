module
public import Ramsey.Implant.Challenge

/-! # The same host allows sparse edge changes for every prescribed neighbourhood -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024

def edgeCost {m : ℕ} (g h : RG m) (c : ℝ) : Prop :=
  ∃ D : Finset (Vert m × Vert m), (D.card:ℝ) ≤ c ∧
    ∀ x y, edge g x y ≠ edge h x y → (x,y) ∈ D ∨ (y,x) ∈ D

def CostGoal : Prop :=
  ∀ (m a b : ℕ) (u : ℝ), 1024 ≤ b → m = 8*b → 0 ≤ u → u ≤ 1/2 →
  ∀ (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a), Injective p →
  ∀ (i : Positions m) (J : Finset (Positions m)), i ∉ J → J.card+1 = b/8 →
  ∀ z : Vert b,
    let μ := (2:ℝ)^b*(1/2)^J.card
    (𝔼 g : RG m, flag (¬ ∀ A : Finset (Vert b), ∃ h : RG m,
      (∀ x y, edge g x y ≠ edge h x y → CanEdit (embedLabel e p) i J z x y) ∧
      edgeCost g h ((J.card:ℝ)^2+J.card*A.card+(1+3*u)*μ) ∧
      (¬ RamseyBad (Positions m) h) ∧
      MonoTuple h (fun j : J => embedLabel e p j z) true ∧
      (∀ x, (∀ j ∈ J, edge h (embedLabel e p j z) (embedLabel e p i x) = true) ↔ x ∈ A) ∧
      (∀ (F : Type) [Field F], Tested F e p h ↔ Spectrum.Determines (rm F (b/32)) (A : Set (Vert b))))) ≤
        2*(1/2:ℝ)^m + Real.exp (-(u^2*μ))

end Ramsey.Implant
