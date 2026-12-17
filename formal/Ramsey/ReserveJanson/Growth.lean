module
public import Ramsey.ReserveJanson.ScaleGoal

/-! # Asymptotics of the three contributions to the overlap sum -/

@[expose] public section
noncomputable section
open Filter Real
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem polynomial_decay (c : ℝ) (d : ℕ) {u : ℝ} (hu : u < 0) :
    Tendsto (fun m : ℕ => c * (m : ℝ) ^ d * (2 : ℝ) ^ (u * (m : ℝ))) atTop (nhds 0) := by
  have hr : (2 : ℝ) ^ u < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) hu
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d (by positivity) hr).const_mul c
  simpa only [rpow_mul_natCast (show (0 : ℝ) ≤ 2 by norm_num), mul_assoc, mul_zero] using h

private theorem third (c : ℝ) (d : ℕ) {u v : ℝ} (hu : u < v) :
    ∀ᶠ m : ℕ in atTop,
      c * (m : ℝ) ^ d * (2 : ℝ) ^ (u * (m : ℝ)) ≤ (2 : ℝ) ^ (v * (m : ℝ)) / 3 := by
  filter_upwards [(polynomial_decay c d (sub_neg.mpr hu)).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 3)] with m hm
  rw [show u * (m : ℝ) = (u - v) * m + v * m by ring, rpow_add (by norm_num), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by ring)

private theorem pairs_eq (m d : ℕ) (C : ℝ) :
    (↑(3 * m : ℕ) : ℝ) ^ 2 * (24 / fullSize m C d ^ 2) =
      216 * C ^ 2 * (m : ℝ) ^ (2 + d * 2) * (2 : ℝ) ^ ((-2 : ℝ) * m) := by
  rw [fullSize, Nat.cast_mul, Nat.cast_ofNat, div_pow, div_div_eq_mul_div,
    show (-2 : ℝ) * m = -((m : ℝ) * 2) by ring, rpow_neg (by norm_num),
    rpow_mul (by norm_num), rpow_natCast, rpow_two, pow_add, pow_mul]
  ring

private theorem middle_eq (m : ℕ) (lam τ : ℝ) :
    6 * ((↑(3 * m : ℕ) : ℝ) * factor m lam τ) ^ 3 =
      162 * (m : ℝ) ^ 3 * (2 : ℝ) ^ ((-(1 - 2 * lam - τ) * 3) * m) := by
  rw [factor, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← rpow_mul_natCast (by norm_num),
    Nat.cast_ofNat]
  rw [show -(1 - 2 * lam - τ) * (m : ℝ) * 3 = -(1 - 2 * lam - τ) * 3 * m by ring]
  ring

private theorem tail_le (m : ℕ) {γ : ℝ} (hm : 5 ≤ γ * m) :
    2 ^ (3 * m) * largeError m γ ≤ (2 : ℝ) ^ ((-2 : ℝ) * m) := by
  rw [largeError, ← rpow_natCast, ← rpow_add (by norm_num)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) m)]

/-- The quadratic cost, geometric series, and large-set term can each be
charged one third of the relaxed target. -/
theorem growth : GrowthGoal := by
  intro C d lam τ γ ζ hC ht hl hg hz
  have ha : (-2 : ℝ) < -2 + ζ / 3 := by linarith
  have hb : -(1 - 2 * lam - τ) * 3 < -2 + ζ / 3 := by linarith
  have hf := (polynomial_decay 3 1 (show -(1 - 2 * lam - τ) < 0 by linarith)).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hnt := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / τ)
  have hng := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (5 / γ)
  filter_upwards [eventually_ge_atTop 1, hnt, hng, hf, third (216 * C ^ 2) (2 + d * 2) ha,
    third 162 3 hb, third 1 0 ha] with m hm hmt hmg hr hp hmid htail
  refine ⟨Nat.le_floor (by simpa using (div_le_iff₀' ht).mp hmt), ?_, ?_, ?_, ?_⟩
  · have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    unfold fullSize
    positivity
  · rw [factor, ← rpow_natCast, ← rpow_add (by norm_num)]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    refine (Nat.floor_le (show 0 ≤ τ * (m : ℝ) by positivity)).trans_eq ?_
    ring
  · simpa only [factor, Nat.cast_mul, Nat.cast_ofNat, pow_one] using hr
  rw [budget, pairs_eq, middle_eq, tolerance]
  simp only [pow_zero, one_mul] at htail
  have hsmall := (tail_le m ((div_le_iff₀' hg).mp hmg)).trans htail
  linarith only [hp, hmid, hsmall]

end Ramsey.ReserveJanson
