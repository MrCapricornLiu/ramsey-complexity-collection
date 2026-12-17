module
public import Ramsey.Window.Challenge

/-! # Quantifying the least certificate degree directly on a simple graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open Local (left right)
open MvPolynomial
open BinaryRamsey

variable {m : ℕ}

def violation (G : SimpleGraph (Vert m)) (c : Bool) (z : Point m) :=
  left z = right z ∨ decide (G.Adj (left z) (right z)) ≠ c

def degree (G : SimpleGraph (Vert m)) (c : Bool) (z : Point m) : ℕ :=
  sInf {d : ℕ | ∃ P : MvPolynomial (Pair m) K,
    P.totalDegree ≤ d ∧ booleanEval P z = 1 ∧
    ∀ w, booleanEval P w = 1 → violation G c w}

def WindowBounds (G : SimpleGraph (Vert m)) : Prop :=
  (∀ u : Equiv.Perm (Vert m), ∀ c z, violation (reindex u G) c z →
    m < degree (reindex u G) c z + (bits m + 2) ∧
    degree (reindex u G) c z ≤ m + bits m + 2) ∧
  (∃ u : Equiv.Perm (Vert m), ∀ c, ∃ z w,
    left z ≠ right z ∧ left w ≠ right w ∧
    violation (reindex u G) c z ∧ violation (reindex u G) c w ∧
    degree (reindex u G) c z ≤ m - bits m + 4 ∧
    m + bits m ≤ degree (reindex u G) c w + 4)

def DirectGoal : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop,
    (𝔼 G : SimpleGraph (Vert m), flag (¬(Uniform G ∧ WindowBounds G))) ≤ 3 * (1/2:ℝ)^m

end Ramsey.Window
