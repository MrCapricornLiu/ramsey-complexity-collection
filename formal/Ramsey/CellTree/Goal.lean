module
public import Ramsey.CellTree.CellGoal
public import Ramsey.Local.Simulate
public import Ramsey.Local.Search

/-! # A size curve below the local degree window -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellTree

open BinaryRamsey Local

def Trees {m : ℕ} (g : RG m) (d w : ℕ) : Prop :=
  let A := ramseyInputs (Positions m) (ZMod 2) g
  Tree A d Set.univ w ∧ ∃ n, n+1 ≤ 2*w ∧ ClauseTree A d ∅ n

def FiniteGoal : Prop :=
  ∀ m t : ℕ, 4 ≤ m → t+2 ≤ m/2 →
    ∀ g : RG m, Unsat (simple g) →
    Trees g (m-t) (2 * (cells m t)^(3*m) * Fintype.card (ClauseIndex m))

def Goal : Prop :=
  ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, ∀ t : ℕ, t+2 ≤ m/2 →
    ∀ g : RG m, Unsat (simple g) →
    Trees g (m-t) (2^(C*(m+t^2)))

end Ramsey.CellTree
