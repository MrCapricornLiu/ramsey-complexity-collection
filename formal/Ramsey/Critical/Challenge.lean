module
public import Ramsey.Core.Joint

@[expose] public section

/-! # Shared products when all initial lines are actual inputs

The static objective depends only on the input functions. There is no
restriction on the number of lines or the number of summands in a line.
The bound on the number of distinct products applies across the entire DAG.
-/

noncomputable section
open scoped Classical
open Module Submodule
open BinaryRamsey
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type}

/-- Over the binary field equality of supports forces equality of lines. -/
def Raw (A : Set (Func σ)) (S : Set (Point σ)) : Prop :=
  ∃ p ∈ A, S = {x | p x ≠ 0}

def Counts (A : Set (Func σ)) (w : ℕ) : Set ℕ :=
  {s | ∃ n, ∃ π : ProductProof (Raw A) w n, π.used.card = s}

def Tests (T : Finset (Func σ)) (I : Space σ) : Prop :=
  (∀ f ∈ T, f ∈ I) ∧ ∀ x, ∃ f ∈ T, f x ≠ 0

/-- The rank of a chosen input family plus half (rounded down)
the number of tests from its linear span. -/
def Prices (A : Set (Func σ)) : Set ℕ :=
  {s | ∃ B T : Finset (Func σ), (↑B : Set (Func σ)) ⊆ A ∧
    Tests T (span K (↑B : Set (Func σ))) ∧
    finrank K (span K (↑B : Set (Func σ))) + T.card / 2 = s}

def Goal : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : Set (Func σ)) (w : ℕ),
    (∀ t ∈ Counts A w, ∃ s ∈ Prices A, s ≤ t) ∧
    ((∀ p ∈ A, p ∈ V σ w) →
      (∀ s ∈ Prices A, ∃ t ∈ Counts A w, t ≤ s) ∧
      ∀ t, IsLeast (Counts A w) t ↔ IsLeast (Prices A) t)

/-- Number of variables controls the worst excess above a minimum core. -/
def Upper : Prop :=
  ∀ (σ I : Type) [Fintype σ] (B : I → Finset (σ × Bool)) (u w : ℕ),
    IsLeast (Core.coreSizes B) u → (∀ i, (B i).card ≤ w) →
    ∃ t ∈ Counts (Core.inputs B) w, t ≤ u + Fintype.card σ / 2

def star (m : ℕ) : Option (Fin m) → Finset (Fin m × Bool)
  | none => Finset.univ.image fun j => (j,true)
  | some j => {(j,false)}

/-- One long clause and all negative units. -/
def Sharp : Prop :=
  ∀ m w : ℕ, 1 ≤ w →
    IsLeast (Core.coreSizes (star m)) (m+1) ∧
    IsLeast (Counts (Core.inputs (star m)) w) (m+1+m/2)

/-- Here u counts actual clauses in the original binary Ramsey input.
This statement is deterministic, including its lower bound at all degrees. -/
def RamseyGoal : Prop :=
  ∀ (m : ℕ) (g : RG m), Unsat (simple g) →
    ∃ u, IsLeast (Core.subformulaSizes (simple g)) u ∧
      (∀ w, ∀ t ∈ Counts (Core.inputs (Core.signed g)) w,
         16*u + m < 16*t + 4) ∧
      (∀ w, 2*m+1 ≤ w → ∃ t ∈ Counts (Core.inputs (Core.signed g)) w,
        t ≤ u + (3*m*m+1)/2)

end Ramsey.Critical
