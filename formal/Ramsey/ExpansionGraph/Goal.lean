module
public import Mathlib

/-! # Constant-degree unique-neighbor expansion -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
namespace Ramsey.ExpansionGraph

variable {P H : Type}

def neigh (E : P → Fin 16 → H) (p : P) : Finset H := univ.image (E p)

def unique [Fintype H] (E : P → Fin 16 → H) (A : Finset P) : Finset H :=
  univ.filter fun h => ∃ p ∈ A, h ∈ neigh E p ∧
    ∀ q ∈ A, h ∈ neigh E q → q = p

def Expand [Fintype H] (E : P → Fin 16 → H) (R : ℕ) : Prop :=
  ∀ A : Finset P, A.card ≤ R → 2*A.card ≤ (unique E A).card

def Goal : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ c : ℕ in atTop,
    ∀ (P H : Type) [Fintype P] [Fintype H], Fintype.card H = c →
      Fintype.card P ≤ 48*c → ∃ E : P → Fin 16 → H, Expand E (c / C)


end Ramsey.ExpansionGraph
