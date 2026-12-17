module
public import Ramsey.Scale.Numbers

/-! # Compare the exact avoidance probability with the upper-tail scale -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

variable {b t : ℕ}


theorem triangle_price (hb : 512 ≤ b) (ht : t+1 = b/8) : t.choose 2 ≤ scale b := by
  calc
    _ ≤ b^2 := by
      rw [Nat.choose_two_right,pow_two]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul (by omega) (by omega))
    _ ≤ 2^(b/8) := by
      have h := Nat.pow_le_pow_right (by omega : 0 < b) (show 2 ≤ 4 by decide)
      exact le_trans (by omega) (poly hb)
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem half_avoid {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    Real.exp (-(2*p)) ≤ 1-p := by
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  exact le_trans (b:=(1-p)*(2*p+1)) (by nlinarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))

theorem exposure (hb : 512 ≤ b) (ht : t+1 = b/8) :
    (2:ℝ)^(b-b/32)*(1/2:ℝ)^t = 2*scale b := by
  unfold scale
  push_cast
  rw [one_div,inv_pow,← div_eq_mul_inv,div_eq_iff (by positivity)]
  rw [mul_assoc,← pow_add,← pow_succ',show b-b/32-b/8+t+1 = b-b/32 by omega]

theorem estimate (hb : 512 ≤ b) (ht : t+1 = b/8) :
    Real.exp (-(5:ℝ)*scale b) ≤
      ((2:ℝ)⁻¹)^t.choose 2 * (1 - (1/2:ℝ)^t)^(2^(b-b/32):ℕ) := by
  have h₁ : Real.exp (-(1:ℝ)) ≤ (2:ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
      |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  have h₂ := half_avoid (p:=(1/2:ℝ)^t) (by positivity)
    (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le h₁ (t.choose 2))
    (pow_le_pow_left₀ (Real.exp_pos _).le h₂ _) (pow_nonneg (Real.exp_pos _).le _)
    (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have hm : (t.choose 2:ℝ) ≤ scale b := by exact_mod_cast triangle_price hb ht
  linarith [exposure hb ht]

end Ramsey.Scale
