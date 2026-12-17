module
public import Ramsey.Spectrum.List

/-! # Prescribed exceptions in one prefix test of a Ramsey graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
open Ramsey.Spectrum


variable {m a b : ℕ}

/-- The available pairs have one anchor as an endpoint, and have the
other endpoint either among the anchors or in the target part. -/
def CanEdit (P : Positions m → Vert b → Vert m) (i : Positions m)
    (J : Finset (Positions m)) (z : Vert b) (x y : Vert m) : Prop :=
  let special := fun v => ∃ j ∈ J, P j z = v
  let other := fun v => special v ∨ ∃ u, P i u = v
  (special x ∧ other y) ∨ (special y ∧ other x)

def Realizes (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a)
    (i : Positions m) (J : Finset (Positions m)) (z : Vert b) (g : RG m) : Prop :=
  ∀ A : Set (Vert b), ∃ h : RG m,
    (∀ x y, edge g x y ≠ edge h x y → CanEdit (embedLabel e p) i J z x y) ∧
    (¬ RamseyBad (Positions m) h) ∧
    MonoTuple h (fun j : J => embedLabel e p j z) true ∧
    (∀ x, (∀ j ∈ J, edge h (embedLabel e p j z) (embedLabel e p i x) = true) ↔ x ∈ A) ∧
    (∀ (F : Type) [Field F], Tested F e p h ↔ Determines (rm F (b/32)) A)

def Goal : Prop :=
  ∀ m a b : ℕ, 1024 ≤ b → m = 8*b →
  ∀ (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a), Injective p →
  ∀ (i : Positions m) (J : Finset (Positions m)), i ∉ J → J.card+1 = b/8 →
  ∀ z : Vert b, (𝔼 g, flag (¬ Realizes e p i J z g)) ≤ 2*(1/2:ℝ)^m

def PrimeGoal : Prop :=
  ∀ b : ℕ, 1024 ≤ b →
    ∃ n : ℕ, dim b (b/32) ≤ (2*b)^14*n ∧
    (∃ P : Finset ℕ, P.card = n ∧ PrimeList b P) ∧
    ∀ (m a : ℕ), m = 8*b →
    ∀ (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a), Injective p →
    ∀ (i : Positions m) (J : Finset (Positions m)), i ∉ J → J.card+1 = b/8 →
    ∀ z : Vert b,
      (𝔼 g, flag (¬ ∀ P : Finset ℕ, P.card ≤ n → PrimeList b P →
        ∃ h : RG m, (∀ x y, edge g x y ≠ edge h x y → CanEdit (embedLabel e p) i J z x y) ∧
          (¬ RamseyBad (Positions m) h) ∧
          ∀ (F : Type) [Field F], Tested F e p h ↔ ringChar F ∉ P)) ≤ 2*(1/2:ℝ)^m

end Ramsey.Implant
