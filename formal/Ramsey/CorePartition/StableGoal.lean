module
public import Ramsey.CorePartition.FailureGoal
public import Ramsey.CorePartition.GraphGoal
public import Ramsey.CoreLocal.RowGoal

/-! # Row stability with arbitrary finite label laws and prescribed target loads -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V : Type} [Fintype I] [Fintype V]

def inputDeviation (p : I → V → ℝ) (A : Table I V) (d : I → ℝ) : ℝ :=
  ∑ i, ∑ u, p i u * |degree p A i u - d i|

structure Stable (ν : ℝ) (p : I → V → ℝ) (A : Table I V) (d : I → ℝ)
    (D : I → I → ℝ) : Prop where
  cost : |mass D univ - inputCost p A| ≤ ν*(Fintype.card I : ℝ)^2
  rows : rowDistance D d ≤ inputDeviation p A d + ν*(Fintype.card I : ℝ)^2

/-- No atom bounds or restrictions on the prescribed target loads. -/
def StablePartitionGoal : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ M H : ℕ,
  ∀ {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
    {p : I → V → ℝ} {A : Table I V},
    H ≤ Fintype.card I → ProductLaw p → Template A → ∀ d : I → ℝ,
    ∃ (G : Type) (_ : Fintype G) (g : I → G) (E : G → G → Prop)
      (D : I → I → ℝ) (T : I → Finset V),
      (∀ i, 9/(Fintype.card I : ℝ)^2 ≤ ∑ u ∈ T i, p i u) ∧
      Prepared ν M A (inputCost p A) (restrict p T) g E D ∧ Stable ν p A d D

def StableUniformGoal : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ M : ℕ, ∀ᶠ m : ℕ in Filter.atTop,
  ∀ {q : ℕ}, 0 < q → ∀ {A : Table (Fin (3*m)) (Fin q)}, Template A →
    ∀ d : Fin (3*m) → ℝ,
    ∃ (G : Type) (_ : Fintype G) (g : Fin (3*m) → G) (E : G → G → Prop)
      (D : Fin (3*m) → Fin (3*m) → ℝ) (T : Fin (3*m) → Finset (Fin q)),
      (∀ i, q ≤ m^2 * (T i).card) ∧
      Prepared ν M A (inputCost (fun _ _ => 1/(q:ℝ)) A) (flat T) g E D ∧
      Stable ν (fun _ _ => 1/(q:ℝ)) A d D

def DominationGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] {p q : I → V → ℝ} {B : Table I V} {c : ℝ},
    (∀ i v, 0 ≤ p i v) → (∀ i v, 0 ≤ q i v) → 0 ≤ c →
    (∀ i v, p i v ≤ c * q i v) → (∀ i j u v, B i j u v = B j i v u) →
    mixedC4 p B ≤ c^4 * mixedC4 q B

def StableBiasedGoal : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ M : ℕ, ∀ᶠ m : ℕ in Filter.atTop,
  ∀ {q : ℕ}, 0 < q → ∀ {A : Table (Fin (3*m)) (Fin q)} {p : Fin (3*m) → Fin q → ℝ},
    Template A → ProductLaw p →
    (∀ i v, 1/(q:ℝ)/2 ≤ p i v ∧ p i v ≤ 2*(1/(q:ℝ))) → ∀ d : Fin (3*m) → ℝ,
    ∃ (G : Type) (_ : Fintype G) (g : Fin (3*m) → G) (E : G → G → Prop)
      (D : Fin (3*m) → Fin (3*m) → ℝ) (T : Fin (3*m) → Finset (Fin q)),
      (∀ i, q ≤ 2*m^2 * (T i).card) ∧
      Prepared ν M A (inputCost p A) (flat T) g E D ∧ Stable ν p A d D

end Ramsey.CorePartition
