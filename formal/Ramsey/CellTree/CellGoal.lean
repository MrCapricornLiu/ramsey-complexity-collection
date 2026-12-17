module
public import Ramsey.Local.Tree

/-! # Independent interpolation on a partition of the binary cube -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellTree

open Parity

def volume (n d : ℕ) := ∑ j ∈ range (d+1), n.choose j
def pieces (n d : ℕ) := 2^n ⌈/⌉ volume n d
def cells (m t : ℕ) :=
  pieces (m/2) ((m-t)/4) * pieces (m-m/2) ((m-t)/4)

def Split (n d : ℕ) : Prop :=
  ∃ c : (Fin n → Bool) → Fin (pieces n d),
    ∀ x, ∃ f ∈ V (Fin n) d, ∀ y, c y = c x → f y = if y = x then 1 else 0

def CellGoal : Prop := ∀ n d : ℕ, 1 ≤ n → d < n → Split n d

/-- The loss is measured in powers of two before raising to k = 3m. -/
def VolumeGoal : Prop :=
  ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, ∀ t : ℕ, t+2 ≤ m/2 →
    (cells m t)^(3*m) ≤ 2^(C*(m+t^2))

end Ramsey.CellTree
