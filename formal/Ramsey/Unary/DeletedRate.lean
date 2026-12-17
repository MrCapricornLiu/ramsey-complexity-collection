module
public import Ramsey.Unary.DeletedLaw
public import Ramsey.Unary.Gain

/-! # The bottom layer dominates the price of edge deletions -/
@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.Unary.Pairs

variable {ε η γ : ℝ} {m j t : ℕ}

lemma low_pair (hε : 0 < ε) (hε' : ε ≤ 1) (he : 2*η ≤ ε)
    (hj : 2 ≤ j) (hj' : 6 ≤ ε*j) (hm : 3*j ≤ m) (hm' : m ≤ 3*j+2)
    (hr : (4*(j:ℝ))^2 ≤ (2:ℝ)^(η*j)) (ht : 2 ≤ t) (ht' : t ≤ 4*j) :
    factor (2^m) (4*j) t ≤ (1 / ((2:ℝ)^ε)^j) / weight (2^m) ε := by
  have hm₁ : 3*(j:ℝ) ≤ m := by exact_mod_cast hm
  have hm₂ : (m:ℝ) ≤ 3*j+2 := by exact_mod_cast hm'
  have ht₁ : (2:ℝ) ≤ t := by exact_mod_cast ht
  have ht₂ : (t:ℝ) ≤ 4*j := by exact_mod_cast ht'
  have hj₁ : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hn : 0 ≤ 3*(j:ℝ) - η*j - ((t:ℝ)+2)/2 := by nlinarith
  have hv := mul_nonneg (sub_nonneg.mpr ht₁) hn
  unfold factor weight
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hr
      (by positivity : (0:ℝ) ≤ 2^m)) t) (by positivity)) ?_
  have hp : (0:ℝ) < 2 := by norm_num
  rw [← rpow_mul_natCast hp.le ε,one_div,← rpow_neg hp.le,← rpow_natCast_mul hp.le,
    ← rpow_natCast (2:ℝ) m,← rpow_sub hp,← rpow_mul_natCast hp.le,
    ← rpow_natCast (2:ℝ) (t.choose 2),← rpow_add hp,Nat.cast_choose_two,← rpow_sub hp]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hm₁ (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ 2-ε by linarith)]

lemma risk_first {m : ℕ} (hm : 2 ≤ m) :
    ((2^m:ℕ):ℝ)^(3*m) * (1/2:ℝ)^((3*m).choose 2) ≤ 2/(2:ℝ)^m := by
  have hp : (0:ℝ) < 2 := by norm_num
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  rw [← pow_mul,one_div,inv_pow,← rpow_natCast (2:ℝ) (m * (3*m)),
    ← rpow_natCast (2:ℝ) ((3*m).choose 2),← div_eq_mul_inv,← rpow_sub hp,
    Nat.cast_choose_two,← rpow_natCast (2:ℝ) m]
  conv_rhs => lhs; rw [← rpow_one (2:ℝ)]
  rw [← rpow_sub hp]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith

end Ramsey.Unary.Pairs
