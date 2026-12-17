module
public import Ramsey.CoreRates.Plan

/-! # Elementary estimates for geometric errors and normalizers -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreRates

open CoreMix CoreFlow CoreLocal
open CoreDrawScale (tol)
open ReserveJanson (polynomial_decay bucketSize cutoff fullSize largeError localFloor)
open scoped Topology

open Rates
variable {b : Rates} {m : ℕ} {u v c : ℝ}

theorem rate_pos (v : ℝ) (m : ℕ) : 0 < rate v m := by unfold rate; positivity
theorem rate_mono (hu : u ≤ v) (m : ℕ) : rate u m ≤ rate v m :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hu (by positivity))
theorem rate_ge (hv : 0 ≤ v) (m : ℕ) : 1 ≤ rate v m :=
  Real.one_le_rpow (by norm_num) (mul_nonneg hv (by positivity))

theorem rate_mul (u v : ℝ) (m : ℕ) : rate u m * rate v m = rate (u+v) m := by
  rw [rate,rate,rate,add_mul,Real.rpow_add (by norm_num)]

theorem rate_pow (u : ℝ) (m r : ℕ) : rate u m ^ r = rate (u*r) m := by
  rw [rate,rate,← Real.rpow_mul_natCast (by norm_num),mul_right_comm]

theorem rate_const (v : ℝ) (m : ℕ) :
    (((2:ℕ)^m:ℕ):ℝ)^v = rate v m := by
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num),mul_comm,rate]

theorem absorb (h : u < v) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, c * rate u m ≤ rate v m := by
  filter_upwards [(polynomial_decay c 0 (sub_neg.mpr h)).eventually_le_const
    (by norm_num : (0:ℝ)<1)] with m hm
  rw [pow_zero,mul_one] at hm
  have hy := mul_le_mul_of_nonneg_right hm (rate_pos v m).le
  change c * rate (u-v) m * rate v m ≤ _ at hy
  rwa [mul_assoc,rate_mul,sub_add_cancel,one_mul] at hy

theorem rate_zero (hu : u < 0) : Tendsto (rate u) atTop (𝓝 0) := by
  unfold rate
  simpa only [pow_zero,one_mul] using polynomial_decay 1 0 hu

theorem Rates.Good.sigma (h : Good b) : 0 < b.σ ∧ b.σ ≤ 1/8 := by
  constructor <;> linarith only [h.margin,h.d.1,h.d.2]

theorem Rates.Good.gap (h : Good b) : 0 < b.a ∧ 4*b.a ≤ b.σ := by
  have ha := mul_le_mul_of_nonneg_left h.cutoff.2 h.d.1.le
  have hb := mul_le_mul_of_nonneg_right h.d.2 h.sigma.1.le
  exact ⟨h.small.1,by linarith only [ha,hb,h.small.2,h.sigma.1]⟩

theorem Rates.Good.above (h : Good b) : b.a ≤ 1/8 := by
  linarith only [h.gap.2,h.sigma.2,h.small.1]

theorem Rates.Good.etanon (b : Rates) (m : ℕ) : 0 ≤ b.eta m := (rate_pos _ _).le

end Ramsey.CoreRates
