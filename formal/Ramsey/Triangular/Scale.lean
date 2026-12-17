module
public import Ramsey.Triangular.Power

/-! # The scale of the Ramsey construction -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

def margin (D : ℝ) := 10000000000 * (D+1)
def loss (t r : ℕ) (A : ℝ) := A*r*(bits t)^2
def alpha (r : ℕ) := ((r:ℝ)+1)/2
def arg (t r : ℕ) (A : ℝ) := alpha r * (t+1) - 16*loss t r A / t
def target (t r : ℕ) (A : ℝ) := (t:ℝ) / Real.exp 1 * two (arg t r A)

/-- Only the scale and the threshold in t depend on the absolute constants. -/
structure Scale (t r n : ℕ) (D A : ℝ) : Prop where
  tt : 4096 ≤ t
  rr : 1 ≤ r
  d : 0 < D
  big : 10000 * (margin D)^2 ≤ A
  late : 4096*A*(bits t)^2 ≤ (t:ℝ)
  approx : (n:ℝ) ≤ target t r A
  full : target t r A < (n:ℝ)+1

namespace Scale

variable {t r n : ℕ} {D A : ℝ} (s : Scale t r n D A)
include s

theorem hp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by have := s.tt; omega)
theorem tr : (4096:ℝ) ≤ t := by exact_mod_cast s.tt
theorem rp : (1:ℝ) ≤ r := by exact_mod_cast s.rr
theorem left : 1 ≤ bits t := bits_lower (by have := s.tt; omega)
theorem high : 1 ≤ margin D := by unfold margin; linarith [s.d]

theorem ample : 10000 ≤ A :=
  calc
    _ = 10000 * (1:ℝ)^2 := by norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) s.high 2)
      (by norm_num : (0:ℝ) ≤ 10000)).trans s.big

theorem lost : 10000*(r:ℝ)*(bits t)^2 ≤ loss t r A :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.ample (Nat.cast_nonneg _))
    (sq_nonneg _)

theorem pay : 16*loss t r A / t ≤ (r:ℝ)/256 := by
  rw [div_le_iff₀ s.hp]
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left s.late (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

theorem time : 4096*(bits t)^2 ≤ (t:ℝ) := by
  linarith only [mul_le_mul_of_nonneg_right s.ample (sq_nonneg (bits t)), s.late,
    sq_nonneg (bits t)]

theorem bits_lt : 4096*bits t ≤ (t:ℝ) := by nlinarith [s.left,s.time]

theorem sqrt_ge : 64*bits t ≤ Real.sqrt t := by
  rw [Real.le_sqrt (by linarith [s.left]) s.hp.le]
  linarith [s.time]

theorem alpha_lo : 1 ≤ alpha r := by unfold alpha; linarith [s.rp]
theorem alpha_hi : alpha r ≤ (r:ℝ) := by unfold alpha; linarith [s.rp]

theorem arg_lo : alpha r * t ≤ arg t r A := by
  unfold arg alpha
  linarith [s.pay,s.rp]

theorem arg_t : (t:ℝ) ≤ arg t r A := by
  apply le_trans _ s.arg_lo
  simpa using mul_le_mul_of_nonneg_right s.alpha_lo s.hp.le

theorem arg_hi : arg t r A ≤ alpha r * (t+1) := by
  have h : 0 ≤ loss t r A := le_trans (by positivity) s.lost
  exact sub_le_self _ (div_nonneg (by positivity) s.hp.le)

theorem lower : two (arg t r A) ≤ (n:ℝ) := by
  have hh : (2:ℝ) ≤ t / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_lt_d9,s.tr]
  have h1 := one_two (s.hp.le.trans s.arg_t)
  have h2 := mul_le_mul_of_nonneg_right hh (tp (arg t r A)).le
  linarith only [h1,h2, show (t:ℝ) / Real.exp 1 * two (arg t r A) < n+1 from s.full]

theorem long : 2 * t ≤ n := by
  have ht : 2 ≤ t := by have := s.tt; omega
  have hj (k : ℕ) (hk : 2 ≤ k) : 2*k ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have hu := (tm s.arg_t).trans s.lower
  rw [tn] at hu
  exact (hj t ht).trans (by exact_mod_cast hu)

theorem tnle : t ≤ n := by have := s.long; omega

theorem npos : 0 < (n:ℝ) :=
  (tp _).trans_le s.lower

theorem small_arg : two (49/100*(r:ℝ)*t) ≤ n := by
  apply le_trans _ s.lower
  apply tm
  apply le_trans _ s.arg_lo
  apply mul_le_mul_of_nonneg_right _ s.hp.le
  unfold alpha
  linarith [s.rp]

theorem upper : (n:ℝ) ≤ two (2*(r:ℝ)*t) := by
  have ht : (t:ℝ)/Real.exp 1 ≤ two (bits t) := by
    exact (div_le_self s.hp.le (by linarith [Real.add_one_le_exp 1])).trans (two_bits _)
  refine s.approx.trans ((mul_le_mul_of_nonneg_right ht (tp _).le).trans ?_)
  rw [←ta]
  apply tm
  have hb : bits t + (r:ℝ) ≤ (r:ℝ)*t := by
    nlinarith [s.rp,s.tr,s.bits_lt]
  linarith [mul_le_mul_of_nonneg_right s.alpha_hi
    (by linarith [s.hp] : (0:ℝ) ≤ t+1), s.arg_hi]

theorem log_low : alpha r * (t+1) - (r:ℝ)/256 ≤ Real.logb 2 n := by
  apply le_trans _ (show arg t r A ≤ Real.logb 2 n by
    apply ts.le_iff_le.mp
    rw [log_id s.npos]
    exact s.lower)
  exact sub_le_sub_left s.pay _

theorem log_base : alpha r * t ≤ Real.logb 2 n := by
  apply le_trans _ s.log_low
  unfold alpha
  linarith [s.rp]

end Scale

end Ramsey.Triangular
