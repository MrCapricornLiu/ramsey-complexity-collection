module
public import Ramsey.CellBands.Gain

/-! # Explicit bounds for the square root and logarithmic offsets -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBands
open CellTree CellDag

variable {m n : ℕ}

theorem root_lower (m : ℕ) : roots m ^ 2 ≤ m := Nat.sqrt_le' _

theorem root_upper (m : ℕ) : m ≤ roots m ^ 2 + 2*roots m := by
  unfold roots
  have h := Nat.lt_succ_sqrt m
  nlinarith

theorem root_large (hm : 2^32 ≤ m) : 65536 ≤ roots m :=
  Nat.le_sqrt.mpr (by norm_num at hm ⊢; exact hm)

theorem room (hr : 65536 ≤ roots m) : 10000 * roots m ≤ m := by
  apply le_trans _ (root_lower m)
  rw [sq]
  exact Nat.mul_le_mul_right _ (by omega)

theorem width_fit (hr : 65536 ≤ roots m) (hn : m ≤ n+roots m) :
    9999 * roots m ^ 2 ≤ 10000*n := by
  have := root_lower m
  have := room hr
  omega

theorem log_square (u : ℕ) (h : 32 ≤ u) : (1000*(u+4))^2 ≤ 2^u := by
  induction u, h using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    rw [pow_succ 2 u]
    nlinarith

theorem high_log (hm : 2^32 ≤ m) :
    1000*(Nat.log 2 (rows m)+4) ≤ roots m := by
  have h₁ : 32 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hm
  have h₂ := (log_square _ h₁).trans (Nat.pow_log_le_self 2 (show m ≠ 0 by omega))
  rw [sq] at h₂
  have h₃ : 1000*(Nat.log 2 m+4) ≤ roots m := Nat.le_sqrt.mpr h₂
  have h₄ : Nat.log 2 (rows m) ≤ Nat.log 2 m :=
    Nat.log_mono_right (by unfold rows; omega)
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right h₄ _)).trans h₃

end Ramsey.CellBands
