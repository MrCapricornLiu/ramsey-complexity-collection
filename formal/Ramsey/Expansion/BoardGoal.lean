module
public import Ramsey.Expansion.Goal
public import Ramsey.ExpansionGraph.Goal

/-! # The restricted board for a constant-degree graph -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.Palette Ramsey.Palette.Maximum BinaryRamsey

namespace Ramsey.Expansion


/-- Two distinct pigeons cannot take the same hole. Equalities compare
images in H, including coincidences between distinct ports. -/
def boardInputs {P H : Type} {a : ℕ} (E : P → Fin 16 → H)
    (σ : Vert a → Fin 16) (F : Type) [Field F] :
    Set (MvPolynomial (P × Fin a) F) :=
  {p | ∃ i j : P, i ≠ j ∧ ∃ u v : Vert a,
    E i (σ u) = E j (σ v) ∧ p = forbid i j u v}

/-- The port fibres need only determine low-degree functions. -/
def BoardGoal : Prop :=
  ∀ (P H : Type) [Fintype P] [Fintype H] (E : P → Fin 16 → H) (R : ℕ),
    40 ≤ R → ExpansionGraph.Expand E R →
    ∀ (a : ℕ) (σ : Vert a → Fin 16) (F : Type) [Field F],
      Rich σ (rm F (a/32)) → ∀ D : ℕ, PC (boardInputs E σ F) D 1 →
      (R/512) * (a/32+1) ≤ D

end Ramsey.Expansion
