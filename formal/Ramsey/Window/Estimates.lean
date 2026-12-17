module
public import Ramsey.Window.Dimension

/-! # Numerical requirements for the logarithmic window -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open Real

def rateDeg (m : ℕ) := m - (bits m + 2)
def dist (m : ℕ) := m * 2^m + 2^(m-1)
def cap (m : ℕ) : ℕ := 2^(2^m/8)
def tests (m : ℕ) : ℕ := 2^m/8+1
def scale (m : ℕ) := ((↑(2*m):ℝ)^6)/4

structure Estimates (m : ℕ) (e κ : ℝ) : Prop where
  degree : bits m + 2 ≤ m
  margin : 4 ≤ κ * e
  bias_pos : 0 < e
  bias_le : e ≤ 1/8
  exponent : 0 < κ
  orbits : κ * exp κ ≤ (2:ℝ)^m / 4
  room : ∀ s l : ℕ, 2^(2*m) ≤ 2^m + 2*s →
    2*l ≤ size (2*m) (rateDeg m) + 2^m →
    (l:ℝ) / s ≤ 1/2 - 4*e
  small : 4 * (2:ℝ)^(2*m) * exp (-κ * e / 2) ≤ cutoff (2*m)
  large : 8 * log ((2:ℝ)^(2*m)+1) ≤ e * scale m
  tail : (cap m:ℝ) * (1/2:ℝ)^(dist m) +
    (2*2^(tests m):ℝ) * exp (-(W m:ℝ) * e^2 / 36) ≤ (1/2:ℝ)^(m*2^m+m+1)

def EstimatesGoal : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, ∃ e κ : ℝ, Estimates m e κ

end Ramsey.Window
