module
public import Ramsey.Mass.Params

@[expose] public section

/-! # Absorbing the cost of the entire rectangle test family -/

noncomputable section
open scoped Classical BigOperators
namespace Ramsey.Mass

variable {m : ℕ}

theorem plenty (hm : 65536 ≤ m) : 8192*scale m^48 ≤ (2:ℝ)^m := by
  unfold scale
  rw [← pow_mul, show (8192:ℝ) = 2^13 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem room (hm : 65536 ≤ m) : 8 ≤ tol m * (2:ℝ)^m := by
  have hK : 1 ≤ scale m := (show 1 ≤ (192:ℝ) by norm_num).trans (scale_small hm).2
  unfold tol
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith only [plenty hm, pow_le_pow_right₀ hK (show 12 ≤ 48 by norm_num),
    one_le_pow₀ hK (n:=12)]

theorem loss (hm : 65536 ≤ m) : 16*(2:ℝ)^m*scale m^24 ≤ tol m^2*(2:ℝ)^(m*2)/512 := by
  unfold tol
  have h : 0 < scale m := by unfold scale; positivity
  rw [inv_pow, ← pow_mul _ 12, show 12*2 = (24:ℕ) by norm_num, pow_mul 2 m 2]
  field_simp
  linarith only [plenty hm]

theorem failure (hm : 65536 ≤ m) :
    (2:ℝ)^(2*(2^m:ℕ)*steps m) * Real.exp (-(tol m^2*((2:ℝ)^m)^2/512)) ≤ (1/2:ℝ)^m := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow,Real.log_pow,one_div,Real.log_inv]
  have ha : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  have hb : 1 ≤ scale m^24 := one_le_pow₀ (by linarith [(scale_small hm).2])
  have hc : (steps m:ℝ) = 4*scale m^24 := by unfold steps scale; push_cast; rfl
  push_cast
  rw [hc, ← pow_mul 2 m 2]
  have h1 : (8*2^m*scale m^24+(m:ℝ)) * Real.log 2 ≤ 8*2^m*scale m^24+m :=
    mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  linarith only [loss hm,h1,ha,mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^m),
    show (0:ℝ) ≤ 2^m by positivity]

end Ramsey.Mass
