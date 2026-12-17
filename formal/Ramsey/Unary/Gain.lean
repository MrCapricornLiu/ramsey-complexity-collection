module
public import Ramsey.Unary.Moments

/-! # Optimizing the overlap exponents at half density -/
@[expose] public section
noncomputable section
open Real Filter
open scoped Topology
namespace Ramsey.Unary.Pairs

variable {γ η : ℝ} {j m t : ℕ}

lemma room (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, (4*(j:ℝ))^2 ≤ (2:ℝ)^(η*j) := by
  have hr : 1 < (2:ℝ)^η := one_lt_rpow (by norm_num) hη
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 2 hr).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))] with j hj
  rw [rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  linarith [(div_lt_iff₀ (show (0:ℝ) < ((2:ℝ)^η)^j by positivity)).mp hj]

lemma space (hη : η ≤ 1/2) (hj : 1 ≤ j) (hm : 3*j ≤ m)
    (hr : (4*(j:ℝ))^2 ≤ (2:ℝ)^(η*j)) : 4*j ≤ 2^m := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hm' : 3*(j:ℝ) ≤ m := by exact_mod_cast hm
  have he : η*j ≤ (m:ℝ) := by nlinarith
  have hp := hr.trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he)
  rw [rpow_natCast] at hp
  exact_mod_cast (show 4*(j:ℝ) ≤ (2:ℝ)^m by nlinarith)

private lemma exponent (hm : 3*j ≤ m) (hr : (4*(j:ℝ))^2 ≤ (2:ℝ)^(η*j)) :
    factor (2^m) (4*j) t ≤ (2:ℝ)^(η*j*t - (3*(j:ℝ)*t - (t:ℝ)^2/2)) := by
  have hm' : 3*(j:ℝ) ≤ m := by exact_mod_cast hm
  unfold factor
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hr
      (by positivity : (0:ℝ) ≤ 2^m)) t) (by positivity)) ?_
  rw [← rpow_natCast (2:ℝ) m,← rpow_sub (by norm_num : (0:ℝ) < 2),
    ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← rpow_natCast (2:ℝ) (t.choose 2),
    ← rpow_add (by norm_num : (0:ℝ) < 2),Nat.cast_choose_two]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) t)]

lemma small_overlap (hη : η ≤ 1/2) (hm : 3*j ≤ m)
    (hr : (4*(j:ℝ))^2 ≤ (2:ℝ)^(η*j)) (ht : 2 ≤ t) (ht' : t ≤ 4*j) :
    factor (2^m) (4*j) t ≤ 1/(2:ℝ)^j := by
  have ht₁ : (2:ℝ) ≤ t := by exact_mod_cast ht
  have ht₂ : (t:ℝ) ≤ 4*j := by exact_mod_cast ht'
  refine (exponent hm hr).trans ?_
  rw [one_div,← rpow_natCast (2:ℝ) j,← rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have hu : η*j ≤ (j:ℝ)/2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) t)]

lemma surplus (hg : 0 < γ) (he : 27*γ < 4-4*η) :
    ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, m ≤ 3*j+2 →
      (j:ℝ) + m*(γ*(3*m)) ≤ (4-4*η)*j^2 := by
  have hpos : 0 < 4-4*η-27*γ := by linarith
  filter_upwards [eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((1+48*γ)/(4-4*η-27*γ)))] with j hj hj'
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hu := (div_le_iff₀ hpos).mp hj'
  intro m hm
  have hm' : (m:ℝ) ≤ 3*j+2 := by exact_mod_cast hm
  have ht : (m:ℝ)^2 ≤ (3*(j:ℝ)+2)^2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left ht hg.le,
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left hj₁ hg.le]

lemma large_overlap (hm : 3*j ≤ m) (hr : (4*(j:ℝ))^2 ≤ (2:ℝ)^(η*j))
    (hη : 0 < η) (hb : (j:ℝ) + m*(γ*(3*m)) ≤ (4-4*η)*j^2)
    (ht : 2*j ≤ t) (ht' : t ≤ 4*j) :
    factor (2^m) (4*j) t ≤ (1/(2:ℝ)^j) / (((2^m:ℕ):ℝ)^(γ*((3*m:ℕ):ℝ))) := by
  have ht₁ : 2*(j:ℝ) ≤ t := by exact_mod_cast ht
  have ht₂ : (t:ℝ) ≤ 4*j := by exact_mod_cast ht'
  refine (exponent hm hr).trans ?_
  push_cast
  rw [one_div,← rpow_natCast (2:ℝ) j,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← rpow_sub (by norm_num : (0:ℝ) < 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ η*j by positivity),
    mul_nonneg (sub_nonneg.mpr ht₂) (sub_nonneg.mpr ht₁)]

end Ramsey.Unary.Pairs
