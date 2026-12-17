module
public import Ramsey.GraphModel

/-! # Deterministic bounds for an order of the unprescribed coordinates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type}

structure Kernel (W : I → I → ℝ) : Prop where
  diag : ∀ i, W i i = 0
  symm : ∀ i j, W i j = W j i
  lo : ∀ i j, 0 ≤ W i j

def mass (W : I → I → ℝ) (S : Finset I) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, W i j) / 2

def load (W : I → I → ℝ) (S : Finset I) (i : I) : ℝ := ∑ j ∈ S, W i j

def preceding (S T : Finset I) (π : I → ℕ) (i : I) : Finset I :=
  S ∪ T.filter (fun j => π j < π i)

def OrderOn (T : Finset I) (π : I → ℕ) :=
  Set.InjOn π ↑T ∧ ∀ i, π i < T.card + 1

def excess (W : I → I → ℝ) (m : ℝ) (S T : Finset I) (π : I → ℕ) : ℝ :=
  ∑ i ∈ T, max (load W (preceding S T π i) i - m) 0

/-- Symmetric kernels need not take integer values. The set U left at the end
of deletion gives the cost in the posterior projection bound. -/
def OrderGoal : Prop :=
  ∀ (I : Type) (W : I → I → ℝ), Kernel W →
    ∀ (m : ℝ) (S T : Finset I), 0 ≤ m → Disjoint S T →
    ∃ (π : I → ℕ) (U : Finset I), OrderOn T π ∧ U ⊆ T ∧
      excess W m S T π ≤ mass W (S ∪ U) - mass W S - m * U.card / 2

/-- A deterministic cut bound suffices for all sets fixed in advance. -/
def CapacityGoal : Prop :=
  ∀ (I : Type) (B F D P p : I → I → ℝ), Kernel B →
    ∀ (m z E : ℝ) (S T : Finset I), 0 ≤ m → Disjoint S T → z ≤ m →
      (∀ V, mass D V ≤ z * V.card) →
      (∀ V, |mass B V - mass P V| ≤ E) →
      (∀ V, |mass F V - mass p V| ≤ E) →
      (∀ i j, 2 * P i j ≤ D i j) →
      (∀ i j, p i j + P i j ≤ D i j) →
    ∃ π, OrderOn T π ∧ mass F S + mass B S + excess B m S T π ≤ z * S.card + 2*E

/-- Order for the forward process. -/
def ForwardGoal : Prop :=
  ∀ (I : Type) (P : I → I → ℝ) (z : ℝ) (T : Finset I),
    (∀ i, P i i = 0) →
    (∀ V ⊆ T, 2 * mass P V ≤ z * V.card) →
    ∃ π, OrderOn T π ∧ ∀ i ∈ T, load P (preceding ∅ T π i) i ≤ z

end Ramsey.CoreCost
