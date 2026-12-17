module
public import Ramsey.CliqueCover.Table

/-! # The logarithmic alphabet bound and an explicit row count -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CliqueCover

variable {M m : ℕ}

theorem row_estimate (hM : 2 ≤ M) (hm : 2 * (M:ℝ) * Real.log M ≤ m) :
    (M:ℝ) * (1 - 1 / (M:ℝ))^(m+1) ≤ 1 / M := by
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hpos : (0:ℝ) < M := by linarith
  have hn : 0 ≤ 1 - 1 / (M:ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  have hbase : 1 - 1 / (M:ℝ) ≤ Real.exp (-(1 / (M:ℝ))) := by
    rw [sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp _
  have hexp : ((m+1:ℕ):ℝ) * (-(1 / (M:ℝ))) ≤ -(2 * Real.log M) := by
    rw [mul_neg,mul_one_div,neg_le_neg_iff]
    apply (le_div_iff₀ hpos).mpr
    push_cast
    linarith
  calc
    _ ≤ (M:ℝ) * Real.exp (-(1 / (M:ℝ)))^(m+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hbase _) hpos.le
    _ ≤ (M:ℝ) * Real.exp (-(2 * Real.log M)) := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hpos.le
    _ = _ := by
      rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hpos]
      field_simp

def width (M : ℕ) := ⌈2 * (M:ℝ) * Real.log M⌉₊

theorem one_le_product (hM : 2 ≤ M) : 1 ≤ (M:ℝ) * Real.log M := by
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hM'
  nlinarith [Real.log_two_gt_d9]

theorem rows_pos (m : ℕ) : 0 < rows m := Nat.succ_pos _

theorem rows_bound (hM : 2 ≤ M) :
    (rows (width M):ℝ) ≤ 13 * (M:ℝ)^2 * (Real.log M)^2 := by
  let z := (M:ℝ) * Real.log M
  have hz : 1 ≤ z := one_le_product hM
  have hceil : (width M:ℝ) < 2 * z + 1 := by
    unfold width z
    rw [mul_assoc]
    exact Nat.ceil_lt_add_one (by change 0 ≤ 2*z; linarith)
  have hw : (width M:ℝ) ≤ 3*z := by linarith
  have hw' : (width M:ℝ) + 1 ≤ 4*z := by linarith
  have hprod := mul_le_mul hw hw' (by positivity) (by linarith)
  have hs : 1 ≤ z^2 := by nlinarith
  rw [rows,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ 3*z*(4*z) + z^2 := add_le_add hprod hs
    _ = _ := by unfold z; ring

end Ramsey.CliqueCover
