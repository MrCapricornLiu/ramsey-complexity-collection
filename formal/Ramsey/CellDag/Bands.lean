module
public import Ramsey.CellTree.CellGoal

/-! # Binomial thresholds for two classes of exceptional rows -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open CellTree

def roots (m : ℕ) := Nat.sqrt m
def rows (m : ℕ) := (m+1)/2+1
def high (m : ℕ) := rows m + Nat.log 2 (rows m) + 1
def degree (m : ℕ) := m - roots m/10
def half (m : ℕ) := degree m/2
def largeWidth (m : ℕ) := m - roots m + 2
def tinyWidth (m : ℕ) := m - roots m/2 + 2

structure Volumes (m : ℕ) : Prop where
  near : 81 * 2^(largeWidth m) ≤ 100 * volume (largeWidth m) (half m)
  rare : 65 * 2^(tinyWidth m) ≤ 100 * volume (tinyWidth m) (half m)
  ratio : 91 * volume m (high m) ≤ 100 * volume m (half m)
  unary : 99 * 2^m ≤ 100 * volume m (degree m - 1)
  pairs : 2^(2*m) ≤ 3 * volume (2*m) (degree m - 2)

def BandsGoal : Prop := ∀ᶠ m : ℕ in atTop, Volumes m

end Ramsey.CellDag
