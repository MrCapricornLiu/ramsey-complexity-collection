module
public import Ramsey.Prune.Goal

/-! # Threshold with a logarithmic correction, and consequences for semantic proofs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open BinaryRamsey Local CellTree
open Parity (K)

/-- A separate assertion at the leading constant 2. -/
def EndpointGoal : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
    (d:ℝ) ≤ 2*m / (Real.logb 2 m + Real.logb 2 (Real.logb 2 m) + 4) →
      failure m d (m/(512*Nat.log 2 m)) ≤ (1/2:ℝ)^(m/(512*Nat.log 2 m))

def ConsequencesGoal : Prop :=
  ∀ (m d t : ℕ) (G : SimpleGraph (Vert m)), Difficult G d t →
    ∀ (u : Equiv.Perm (Vert m)) (g : RG m), simple g = reindex u G →
      (∀ l, ClauseTree (ramseyInputs (Positions m) K g) d ∅ l → 2 * 2^(3*t^2) ≤ l+1) ∧
      (∀ l, Tree (ramseyInputs (Positions m) K g) d Set.univ l → 2^(3*t^2) ≤ l) ∧
      ∀ n (π : ResPC (ramseyInputs (Positions m) K g) d n) (D : Fin n → ℕ),
        (∀ i, (∃ P ∈ ramseyInputs (Positions m) K g,
                ∀ x, falsifies (π.line i) x → booleanEval P x = 1) ∨
              ∃ j k, j < i ∧ k < i ∧ D j < D i ∧ D k < D i ∧
                ∀ x, falsifies (π.line i) x →
                  falsifies (π.line j) x ∨ falsifies (π.line k) x) →
        ∀ i, (∀ x, falsifies (π.line i) x) → 3*t^2 ≤ D i

end Ramsey.Prune
