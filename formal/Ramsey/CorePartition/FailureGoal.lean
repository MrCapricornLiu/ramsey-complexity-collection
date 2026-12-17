module
public import Ramsey.CoreCost.TangentGoal

/-! # Transferring a failed capacity test to the original position costs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost

variable {I : Type} [Fintype I]

def rowDistance (D : I → I → ℝ) (d : I → ℝ) : ℝ :=
  ∑ i, |load D univ i - d i|

def OutsideGoal : Prop :=
  ∀ {I : Type} [Fintype I] {D : I → I → ℝ} {d : I → ℝ} {Δ : ℝ},
    Kernel D → rowDistance D d ≤ Δ → ∀ U : Finset I,
    (∑ i ∈ Uᶜ, d i) ≤ 2*(mass D univ - mass D U) + Δ

def CapacityFailureGoal : Prop :=
  ∀ {I : Type} [Fintype I] {D W : I → I → ℝ} {H Δ z : ℝ},
    Kernel D → Kernel W → mass D univ ≤ H →
    rowDistance D (fun i => 2 * load W univ i) ≤ Δ → 0 ≤ z →
    (¬ ∀ U, mass (charge D) U ≤ z * U.card) →
    ∃ U : Finset I, U.Nonempty ∧ 2*z^2 ≤ mass D U ∧
      z*((U.card:ℝ) - 2*z)^2 ≤ 2*U.card*(H - 2*z^2) ∧
      mass W univ - mass W U ≤ H - 2*z^2 + Δ/2

/-- The resulting set has close to 2m positions independently of the
ambient size. W records the original costs before doubling. -/
def LocalizationGoal : Prop :=
  ∀ {I : Type} [Fintype I] {D W : I → I → ℝ} {m ε a : ℝ},
    Kernel D → Kernel W → 0 < m → 0 < ε → ε ≤ 1 → 0 ≤ a → a ≤ ε^2/1024 →
    mass D univ ≤ 2*(1+2*a)*m^2 →
    rowDistance D (fun i => 2 * load W univ i) ≤ a*m^2 →
    (¬ ∀ U, mass (charge D) U ≤ (1-a)*m*U.card) →
    ∃ U : Finset I, |(U.card:ℝ) - 2*m| ≤ ε*m ∧
      mass W univ - mass W U ≤ ε*m^2

end Ramsey.CorePartition
