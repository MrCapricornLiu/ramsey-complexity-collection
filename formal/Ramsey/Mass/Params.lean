module
public import Ramsey.Mass.Lists

@[expose] public section

/-! # Explicit parameters for 3m positions and an alphabet of size 2^m -/

noncomputable section
open scoped Classical BigOperators
namespace Ramsey.Mass

def scale (m : ℕ) := (2:ℝ)^(m/128)

def tol (m : ℕ) := (scale m^12)⁻¹

def steps (m : ℕ) := 4 * (2^(m/128):ℕ)^24

variable {m : ℕ}

theorem scale_growth {n : ℕ} (hn : 20 ≤ n) : 8192*(n+1) ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

theorem scale_small (hm : 65536 ≤ m) : 16*(3*(m:ℝ)) ≤ scale m ∧ 192 ≤ scale m := by
  have h := scale_growth (show 20 ≤ m/128 by omega)
  unfold scale
  constructor
  · exact_mod_cast (show 16*(3*m) ≤ 2^(m/128) by omega)
  · exact_mod_cast (show 192 ≤ 2^(m/128) by omega)

theorem scale_exp (hm : 65536 ≤ m) : Real.exp (4*((m:ℝ)/4096)) ≤ scale m := by
  unfold scale
  rw [← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
  have h : (m:ℝ) ≤ 256*(m/128:ℕ) := by exact_mod_cast (show m ≤ 256*(m/128) by omega)
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [h,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (m/128))]

theorem tol_pos (m : ℕ) : 0 < tol m := by unfold tol scale; positivity

theorem steps_pos (m : ℕ) : 0 < steps m := by unfold steps; positivity

theorem enough_steps (m : ℕ) : 2 < (steps m:ℝ) * tol m^2 := by
  unfold tol steps scale
  push_cast
  rw [mul_assoc,inv_pow,← pow_mul _ 12,show 12*2 = (24:ℕ) by norm_num,
    mul_inv_cancel₀ (by positivity)]
  norm_num

theorem density (hm : 65536 ≤ m) {s : ℝ} (hs : s ≤ (m:ℝ)^2/2^31) :
    4*(s + (3*(m:ℝ))^2*tol m) ≤ ((m:ℝ)/4096)^2 := by
  have ht : tol m ≤ ((16:ℝ)^12)⁻¹ :=
    inv_anti₀ (by norm_num : (0:ℝ) < 16^12) (pow_le_pow_left₀ (by norm_num)
       (show 16 ≤ scale m by linarith [(scale_small hm).2]) 12)
  linarith only [hs, mul_le_mul_of_nonneg_left ht (sq_nonneg (3*(m:ℝ))),sq_nonneg (m:ℝ)]

theorem score_bound {k K : ℝ} (hk : 0 ≤ k) (hc : 16*k ≤ K) (hK : 192 ≤ K) :
    k*K + k*error k (K^2) K (K^12)⁻¹ < K^2/4 := by
  have h1 : 1 ≤ K := by linarith
  have h0 : 0 < K := by linarith
  have h' : k*error k (K^2) K (K^12)⁻¹ ≤ 12*K := calc
    _ = 4*k^2/(K^5) + 8*k^4/(K^3) := by unfold error; field_simp; ring
    _ ≤ 4*K + 8*K := by
      have h : k ≤ K := by linarith
      apply add_le_add
      · apply (div_le_iff₀ (by positivity)).mpr
        linarith only [pow_le_pow_left₀ hk h 2,
          pow_le_pow_right₀ h1 (show 2 ≤ 6 by norm_num)]
      · apply (div_le_iff₀ (by positivity)).mpr
        linarith only [pow_le_pow_left₀ hk h 4]
    _ = 12*K := by ring
  linarith only [h',h0,mul_le_mul_of_nonneg_right hc h0.le,mul_le_mul_of_nonneg_right hK h0.le]

theorem fit (hm : 65536 ≤ m) :
    (3*(m:ℝ))*scale m + (3*(m:ℝ))*error (3*(m:ℝ)) (scale m^2) (scale m) (tol m) <
    scale m^2/4 := score_bound (by positivity) (scale_small hm).1 (scale_small hm).2

end Ramsey.Mass
