module
public import Ramsey.Window.Estimates

/-!
# Simultaneous estimates for the logarithmic window

Use `κ = m / 4` and `e = B / (64 √m)`, where `B = bits m + 1`.
The proof gives the explicit sufficient conditions `m ≥ 8` and `B ≥ 10^12`.

* The central binomial coefficient is at least `4^m / (2 √m)`.
  At distance `k` from the center, the fractional loss is at most `k² / m`.
  Each of the `B` omitted layers below the center thus contributes at least
  half the central coefficient. This gives the room for both diagonal
  corrections in the bound on the rate.
* The bias satisfies `κ e / 2 = B √m / 512`. The large lower bound on `B`
  ensures that this absorbs both the logarithm of the prefactor and the
  exponent in `cutoff (2 * m)`.
* In the tail bound each term is bounded by half the target. For the
  second term it suffices to use `m e ≥ 16` and `log 2 ≤ 1`.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Ramsey.Window
namespace EstimateProof

/-! ## Binomial layers near the center -/

/-- The central binomial coefficient is at least `4^m / (2 √m)`. -/
lemma central {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (2 * m) ≤ 2 * √(m : ℝ) * m.centralBinom := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.centralBinom, Nat.choose]
  | succ m hm ih =>
    have hc : ((m : ℝ) + 1) * (m + 1).centralBinom =
        2 * (2 * (m : ℝ) + 1) * m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hs : 4 * √(m : ℝ) * (m + 1) ≤ √((m : ℝ) + 1) * (2 * (2 * m + 1)) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, sq_sqrt (by positivity), mul_pow (√((m : ℝ) + 1)),
        sq_sqrt (by positivity)]
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.cast_add, Nat.cast_one]
    apply le_of_mul_le_mul_right _ (show 0 < (m : ℝ) + 1 by positivity)
    calc
      _ ≤ (2 * √(m : ℝ) * m.centralBinom) * 2 ^ 2 * (m + 1) := by gcongr
      _ = (4 * √(m : ℝ) * (m + 1)) * (2 * m.centralBinom) := by ring
      _ ≤ (√((m : ℝ) + 1) * (2 * (2 * m + 1))) * (2 * m.centralBinom) := by gcongr
      _ = _ := by
        linarith only [congrArg (√((m : ℝ) + 1) * ·) hc]

/-- The fractional loss at distance `k` from the center is at most
`k² / m` for positive `m`. This form avoids division. -/
lemma deficit {m k : ℕ} (hk : k ≤ m) :
    m * m.centralBinom ≤ m * (2 * m).choose (m - k) + k ^ 2 * m.centralBinom := by
  induction k with
  | zero => simp [Nat.centralBinom]
  | succ k ih =>
    have h := Nat.choose_succ_right_eq (2 * m) (m - (k + 1))
    rw [show m - (k + 1) + 1 = m - k by omega,
      show 2 * m - (m - (k + 1)) = m + k + 1 by omega] at h
    have he : m * (2 * m).choose (m - k) =
        k * (2 * m).choose (m - k) + (m + k + 1) * (2 * m).choose (m - (k + 1)) := by
      calc
        _ = ((m - k) + k) * (2 * m).choose (m - k) := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := by linarith only [h]
    have h₁ := Nat.mul_le_mul_left k (Nat.choose_le_centralBinom (m - k) m)
    have h₂ := Nat.mul_le_mul_left (k + 1) (Nat.choose_le_centralBinom (m - (k + 1)) m)
    linarith only [ih (by omega), he, h₁, h₂]

lemma layer {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) (hsmall : 2 * k ^ 2 ≤ m) :
    m.centralBinom ≤ 2 * (2 * m).choose (m - k) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m from hm)
  linarith only [deficit hk, Nat.mul_le_mul_right m.centralBinom hsmall]

lemma lower_half (m : ℕ) :
    2 * (∑ i ∈ range m, (2 * m).choose i) ≤ 2 ^ (2 * m) := by
  have he : (∑ i ∈ Ico (m + 1) (2 * m + 1), (2 * m).choose i) =
      ∑ i ∈ range m, (2 * m).choose i := by
    have hr := sum_Ico_reflect (Nat.choose (2 * m)) 0 (show m ≤ 2 * m + 1 by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega, Nat.sub_zero, ← range_eq_Ico] at hr
    rw [← hr]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    exact Nat.choose_symm (by omega)
  have h := sum_range_add_sum_Ico (Nat.choose (2 * m)) (show m + 1 ≤ 2 * m + 1 by omega)
  rw [he, sum_range_succ, Nat.sum_range_choose] at h
  omega

/-- Number of full layers removed below the central layer. -/
def width (m : ℕ) : ℕ := bits m + 1

lemma size_gap {m : ℕ} (hm : 1 ≤ m) (hdeg : bits m + 2 ≤ m)
    (hwidth : 2 * width m ^ 2 ≤ m) :
    2 * size (2 * m) (rateDeg m) + width m * m.centralBinom ≤ 2 ^ (2 * m) := by
  have hr : rateDeg m + 1 ≤ m := by
    unfold rateDeg
    omega
  have hw : m - (rateDeg m + 1) = width m := by
    unfold rateDeg width
    omega
  have he := sum_range_add_sum_Ico (Nat.choose (2 * m)) hr
  have hs : width m * m.centralBinom ≤
      2 * ∑ i ∈ Ico (rateDeg m + 1) m, (2 * m).choose i := by
    rw [mul_sum]
    calc
      _ = ∑ _i ∈ Ico (rateDeg m + 1) m, m.centralBinom := by
        rw [sum_const, Nat.card_Ico, hw, smul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi, hi'⟩ := mem_Ico.mp hi
        have hk : m - i ≤ width m := by omega
        have h := layer hm (Nat.sub_le m i) (le_trans
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2)) hwidth)
        rwa [Nat.sub_sub_self hi'.le] at h
  unfold size
  have := lower_half m
  omega

/-! ## Elementary parameter bounds -/

lemma eventually_width (k : ℕ) : ∀ᶠ m : ℕ in Filter.atTop, k ≤ width m := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ k)] with m hm
  exact (Nat.le_log_of_pow_le (by norm_num : 1 < 2) hm).trans (Nat.le_succ _)

lemma width_square_aux {n : ℕ} (hn : 16 ≤ n) : 4 * (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h := Nat.pow_le_pow_left (show 3 * (n + 1 + 1) ≤ 4 * (n + 1) by omega) 2
    rw [mul_pow 3, mul_pow 4] at h
    rw [pow_succ 2 n]
    omega

lemma width_square {m : ℕ} (hm : 1 ≤ m) (h : 17 ≤ width m) :
    4 * width m ^ 2 ≤ m := by
  have hb : 16 ≤ bits m := by
    unfold width at h
    omega
  exact (width_square_aux hb).trans (Nat.pow_log_le_self 2 (by omega))

lemma padding {m : ℕ} (hm : 8 ≤ m) : 8 * (m + 2) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

lemma log_two_low : 1 / 2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  linarith

lemma log_two_high : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma log_width {m : ℕ} (hm : 1 ≤ m) : log (m : ℝ) ≤ width m := by
  have h : (m : ℝ) < (2 : ℝ) ^ width m := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  have he := log_le_log (show 0 < (m : ℝ) by exact_mod_cast (show 0 < m from hm)) h.le
  rw [log_pow] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) log_two_high)

/-- Bias used in all of the estimates. -/
def bias (m : ℕ) : ℝ := (width m : ℝ) / (64 * √(m : ℝ))

lemma bias_eq {m : ℕ} (hm : 1 ≤ m) : 64 * bias m * √(m : ℝ) = width m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  unfold bias
  field_simp

lemma bias_times {m : ℕ} (hm : 1 ≤ m) :
    64 * (m : ℝ) * bias m = width m * √(m : ℝ) := by
  rw [← bias_eq hm]
  have h : √(m : ℝ) ^ 2 = m := sq_sqrt (by positivity)
  linarith only [congrArg (bias m * ·) h]

lemma bias_pos {m : ℕ} (hm : 1 ≤ m) : 0 < bias m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  unfold bias width
  positivity

lemma bias_le {m : ℕ} (hm : 1 ≤ m) (h : 4 * width m ^ 2 ≤ m) : bias m ≤ 1 / 8 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hw : (width m : ℝ) ≤ √(m : ℝ) := le_sqrt_of_sq_le (by exact_mod_cast
    (show width m ^ 2 ≤ m by omega))
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hm')
  linarith only [bias_eq hm, hw, sqrt_nonneg (m : ℝ)]

lemma width_root {m : ℕ} (hm : 1 ≤ m) (hw : 10000 ≤ width m) :
    10000 ≤ (width m : ℝ) * √(m : ℝ) := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact (show (10000 : ℝ) ≤ width m by exact_mod_cast hw).trans
    (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr h))

lemma margin {m : ℕ} (hm : 1 ≤ m) (hw : 10000 ≤ width m) :
    16 ≤ (m : ℝ) * bias m := by
  linarith only [width_root hm hw, bias_times hm]

lemma width_le_square (m : ℕ) : width m ≤ width m ^ 2 := by
  have hp : 0 < width m := Nat.succ_pos _
  simpa using Nat.pow_le_pow_right hp (show 1 ≤ 2 by norm_num)

lemma degree {m : ℕ} (hw : 4 * width m ^ 2 ≤ m) : bits m + 2 ≤ m := by
  have h := width_le_square m
  unfold width at *
  omega

lemma orbits {m : ℕ} (hm : 1 ≤ m) (hw : 4 * width m ^ 2 ≤ m) :
    (m : ℝ) / 4 * exp ((m : ℝ) / 4) ≤ (2 : ℝ) ^ m / 4 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have h := width_le_square m
  have hle : 4 * (width m : ℝ) ≤ m := by exact_mod_cast (show 4 * width m ≤ m by omega)
  have hbound : (m : ℝ) * exp ((m : ℝ) / 4) ≤ (2 : ℝ) ^ m := by
    calc
      _ = exp (log m + (m : ℝ) / 4) := by rw [exp_add, exp_log hm']
      _ ≤ exp ((m : ℝ) * log 2) := by
        apply exp_le_exp.mpr
        linarith only [hle, log_width hm, mul_le_mul_of_nonneg_left log_two_low hm'.le]
      _ = _ := by rw [exp_nat_mul, exp_log (by norm_num)]
  linarith only [hbound]

/-! ## Available dimension -/

/-- The gap from the omitted layers is enough to absorb both diagonal
corrections to the numerator and denominator. -/
lemma room_arith {A e C b z S s l : ℝ} (hA : 1 < A) (he : 0 < e) (he' : e ≤ 1 / 8)
    (hmul : 1 ≤ A * e) (hb : 64 * e * z = b)
    (hc : A ^ 2 ≤ 2 * z * C) (hgap : 2 * S + b * C ≤ A ^ 2)
    (hs : A ^ 2 ≤ A + 2 * s) (hl : 2 * l ≤ S + A) :
    l / s ≤ 1 / 2 - 4 * e := by
  have ha := one_pos.trans hA
  have hs' : 0 < s := by
    linarith only [hs, mul_lt_mul_of_pos_left hA ha]
  have hgap' : 2 * S + 32 * e * A ^ 2 ≤ A ^ 2 := by
    rw [← hb] at hgap
    linarith only [hgap, mul_le_mul_of_nonneg_left hc he.le]
  apply (div_le_iff₀ hs').mpr
  have hu : 0 ≤ 1 / 2 - 4 * e := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hs hu
  have h₂ := mul_le_mul_of_nonneg_left hmul ha.le
  linarith only [h₁, h₂, hgap', hl, hmul, ha]

lemma room {m : ℕ} (hm : 8 ≤ m) (hw : 10000 ≤ width m) (hsq : 4 * width m ^ 2 ≤ m)
    (s l : ℕ) (hs : 2 ^ (2 * m) ≤ 2 ^ m + 2 * s)
    (hl : 2 * l ≤ size (2 * m) (rateDeg m) + 2 ^ m) :
    (l : ℝ) / s ≤ 1 / 2 - 4 * bias m := by
  have hm' : 1 ≤ m := by omega
  have hpadded := padding hm
  have hA : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (show m ≤ 2 ^ m by omega)
  have hA' : 1 < (2 : ℝ) ^ m := by exact_mod_cast (show 1 < 2 ^ m by omega)
  have he := bias_pos hm'
  have hmul : 1 ≤ (2 : ℝ) ^ m * bias m := by
    linarith only [margin hm' hw, mul_le_mul_of_nonneg_right hA he.le]
  have hp : ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * m) := by
    rw [← pow_mul, Nat.mul_comm]
  apply room_arith (C := m.centralBinom) (S := size (2 * m) (rateDeg m))
    hA' he (bias_le hm' hsq) hmul (bias_eq hm')
  · rw [hp]
    exact central hm'
  · rw [hp]
    exact_mod_cast size_gap hm' (degree hsq) (by omega)
  · rw [hp]
    exact_mod_cast hs
  · exact_mod_cast hl

/-! ## The two exponential scales -/

/-- The only scale comparison requiring a large lower bound on the width. -/
lemma root_log {M b : ℝ} (hm : 1 ≤ M) (hb : 1000000000000 ≤ b)
    (hl : log (2 * M) ≤ 2 * b) :
    200000 * √(2 * M * log (2 * M)) ≤ b * √M := by
  have hm' : 0 ≤ M := by linarith
  have hb' : 0 ≤ b := by linarith
  have hpos : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), mul_pow b, sq_sqrt hm']
  linarith only [mul_le_mul_of_nonneg_left hl hm',
    mul_le_mul_of_nonneg_left hb (mul_nonneg hm' hb'), mul_nonneg hm' hb']

lemma small {m : ℕ} (hm : 1 ≤ m) (hw : 1000000000000 ≤ width m) :
    4 * (2 : ℝ) ^ (2 * m) * exp (-((m : ℝ) / 4) * bias m / 2) ≤ cutoff (2 * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw' : (1000000000000 : ℝ) ≤ width m := by exact_mod_cast hw
  have hlog : log (2 * (m : ℝ)) ≤ 2 * width m := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith only [log_two_high, log_width hm, hw']
  have he : log 4 + -((m : ℝ) / 4) * bias m / 2 ≤
      -100 * √(2 * m * log (2 * m)) := by
    linarith only [root_log hm' hw' hlog, width_root hm (by omega), bias_times hm,
      log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [cutoff, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = (2 : ℝ) ^ (2 * m) * exp (log 4 + -((m : ℝ) / 4) * bias m / 2) := by
      rw [exp_add, exp_log (by norm_num)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)

lemma large {m : ℕ} (hm : 1 ≤ m) (hw : 10000 ≤ width m) :
    8 * log ((2 : ℝ) ^ (2 * m) + 1) ≤ bias m * scale m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : log ((2 : ℝ) ^ (2 * m) + 1) ≤ 2 * (m : ℝ) + 1 := by
    calc
      _ ≤ log ((2 : ℝ) ^ (2 * m + 1)) := by
        apply log_le_log (by positivity)
        rw [pow_succ]
        linarith only [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := 2 * m)]
      _ ≤ _ := by
        rw [log_pow]
        push_cast
        exact mul_le_of_le_one_right (by positivity) log_two_high
  have hs : scale m = 16 * (m : ℝ) ^ 6 := by
    unfold scale
    push_cast
    ring
  have hpow : (m : ℝ) ≤ (m : ℝ) ^ 5 := by
    simpa using pow_le_pow_right₀ hm' (show 1 ≤ 5 by norm_num)
  rw [hs]
  linarith only [hlog, hm', hpow, mul_le_mul_of_nonneg_right (margin hm hw)
    (show 0 ≤ (m : ℝ) ^ 5 by positivity)]

/-! ## Tail estimates -/

lemma exp_half {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) : exp (-x) ≤ (1 / 2 : ℝ) ^ n := by
  calc
    _ ≤ exp ((n : ℝ) * -log 2) := by
      apply exp_le_exp.mpr
      linarith only [h, mul_le_mul_of_nonneg_left log_two_high (Nat.cast_nonneg (α := ℝ) n)]
    _ = _ := by rw [exp_nat_mul, exp_neg, exp_log (by norm_num), one_div]

lemma half_shift {a b c : ℕ} (h : a + b ≤ c) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ c ≤ (1 / 2 : ℝ) ^ b := by
  calc
    _ ≤ (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + b) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity)
    _ = _ := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num

/-- Retaining one extra power of one half in each summand pays for addition. -/
lemma tail_indices {m : ℕ} (hm : 8 ≤ m) :
    2 ^ m / 8 + (m * 2 ^ m + m + 1 + 1) ≤ dist m ∧
    (tests m + 1) + (m * 2 ^ m + m + 1 + 1) ≤ 3 * m * 2 ^ m := by
  have h := padding hm
  have he : 2 ^ (m - 1) * 2 = 2 ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have ha : 2 ^ m ≤ m * 2 ^ m := by
    simpa using Nat.mul_le_mul_right (2 ^ m) (show 1 ≤ m by omega)
  unfold dist tests
  rw [mul_assoc 3]
  omega

lemma tail_rate {m : ℕ} (hm : 1 ≤ m) (hw : 10000 ≤ width m) :
    ((3 * m * 2 ^ m : ℕ) : ℝ) ≤ (W m : ℝ) * bias m ^ 2 / 36 := by
  have h : (16 : ℝ) ^ 2 ≤ ((m : ℝ) * bias m) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (margin hm hw) 2
  have hp : (0 : ℝ) ≤ 2 ^ m * (m : ℝ) := by positivity
  unfold W
  push_cast
  linarith only [hp, mul_le_mul_of_nonneg_left h hp]

lemma tail {m : ℕ} (hm : 8 ≤ m) (hw : 10000 ≤ width m) :
    (cap m : ℝ) * (1 / 2 : ℝ) ^ (dist m) +
      (2 * 2 ^ (tests m) : ℝ) * exp (-(W m : ℝ) * bias m ^ 2 / 36) ≤
        (1 / 2 : ℝ) ^ (m * 2 ^ m + m + 1) := by
  obtain ⟨ha, hb⟩ := tail_indices hm
  have hfirst : (cap m : ℝ) * (1 / 2 : ℝ) ^ (dist m) ≤
      (1 / 2 : ℝ) ^ (m * 2 ^ m + m + 1 + 1) := by
    rw [cap, Nat.cast_pow, Nat.cast_ofNat]
    exact half_shift ha
  have hsecond : (2 * 2 ^ (tests m) : ℝ) * exp (-(W m : ℝ) * bias m ^ 2 / 36) ≤
      (1 / 2 : ℝ) ^ (m * 2 ^ m + m + 1 + 1) := by
    rw [mul_comm (2 : ℝ) (2 ^ (tests m)), ← pow_succ, neg_mul, neg_div]
    apply le_trans _ (half_shift hb)
    exact mul_le_mul_of_nonneg_left (exp_half (tail_rate (by omega) hw)) (by positivity)
  apply (add_le_add hfirst hsecond).trans_eq
  rw [pow_succ]
  ring

/-- The choice of parameters works for all sufficiently large binary logarithms. -/
lemma estimates_at {m : ℕ} (hm : 8 ≤ m) (hw : 1000000000000 ≤ width m) :
    Estimates m (bias m) ((m : ℝ) / 4) := by
  have hm' : 1 ≤ m := by omega
  have hw' : 10000 ≤ width m := by omega
  have hs := width_square hm' (by omega)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm')
  exact {
    degree := degree hs
    margin := by linarith only [margin hm' hw']
    bias_pos := bias_pos hm'
    bias_le := bias_le hm' hs
    exponent := by positivity
    orbits := orbits hm' hs
    room := room hm hw' hs
    small := small hm' hw
    large := large hm' hw'
    tail := tail hm hw' }

end EstimateProof

/-- Simultaneous numerical estimates for the logarithmic window. -/
theorem estimates : EstimatesGoal := by
  unfold EstimatesGoal
  filter_upwards [Filter.eventually_ge_atTop 8, EstimateProof.eventually_width 1000000000000]
    with m hm hw
  exact ⟨_, _, EstimateProof.estimates_at hm hw⟩

end Ramsey.Window
