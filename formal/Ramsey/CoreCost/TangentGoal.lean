module
public import Ramsey.CoreCost.Goal

/-! # Balancing the deferred and forward loads with one probability -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type}

def defer (d : ℝ) : ℝ := d / (1+d)

def plan (D : I → I → ℝ) : I → I → ℝ := fun i j => defer (D i j)

def charge (D : I → I → ℝ) : I → I → ℝ := fun i j => 2 * defer (D i j)

def TangentGoal : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
    0 ≤ defer d ∧ defer d ≤ 1/2 ∧ (1 - defer d) * d = defer d ∧
    ∀ s z : ℝ, (s + 2*z)^2 * defer d ≤ s^2 * d + 4*z^2

def StabilityGoal : Prop :=
  ∀ (I : Type) (D : I → I → ℝ), (∀ i j, 0 ≤ D i j) →
    ∀ S : Finset I, S.Nonempty → ∀ z : ℝ, 0 ≤ z →
    z * S.card ≤ mass (charge D) S →
      2*z^2 ≤ mass D S ∧
      z * ((S.card:ℝ) - 2*z)^2 ≤ 2*S.card*(mass D S - 2*z^2)

def PlanGoal : Prop :=
  ∀ (I : Type) (D : I → I → ℝ) (z : ℝ) (T : Finset I),
    (∀ i j, 0 ≤ D i j) → (∀ i, D i i = 0) → 0 ≤ z → mass D T ≤ 2*z^2 →
    (∀ S ⊆ T, mass (charge D) S ≤ z * S.card) ∧
    (∃ π, OrderOn T π ∧ ∀ i ∈ T, load (plan D) (preceding ∅ T π i) i ≤ z) ∧
    ∀ (B F : I → I → ℝ) (m E : ℝ) (S : Finset I), Kernel B →
      z ≤ m → S ⊆ T →
      (∀ V, |mass B V - mass (plan D) V| ≤ E) →
      (∀ V, |mass F V - mass (plan D) V| ≤ E) →
      ∃ π, OrderOn (T \ S) π ∧
        mass F S + mass B S + excess B m S (T \ S) π ≤ z * S.card + 2*E

end Ramsey.CoreCost
