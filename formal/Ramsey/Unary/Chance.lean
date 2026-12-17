module
public import Ramsey.Unary.Model
public import Ramsey.Union

@[expose] public section
/-! # Finite probability models for unary clique -/
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary

variable {ι V Ω : Type}

/-- The list at every row contains at least D common neighbors of each
set of size at most w. -/
def Many (R : V → V → Prop) (A : ι → V → Prop) (w D : ℕ) : Prop :=
  ∀ i, ∀ W : Finset V, W.card ≤ w → ∃ U : Finset V, D ≤ U.card ∧
    ∀ v ∈ U, A i v ∧ ∀ u ∈ W, R v u

/-- Enumerate an arbitrary set of size at most w, allowing blank slots. -/
def listed {w : ℕ} (f : Fin w → Option V) : Finset V := (univ.image f).eraseNone

/-- Independent uniform samples on unordered pairs with an arbitrary
edge event. Only entries strictly above the diagonal are consulted. -/
def rand [LinearOrder V] (P : Ω → Prop) (g : V × V → Ω) (v u : V) : Prop :=
  v ≠ u ∧ P (g (min v u, max v u))

def hasClique (R : V → V → Prop) (k : ℕ) : Prop :=
  ∃ x : Fin k → V, ∀ i j, i ≠ j → R (x i) (x j)

def loss (n k w : ℕ) (z : ℝ) : ℝ := k * ((n : ℝ) + 1)^w * z

end Ramsey.Unary
