module
public import Ramsey.Triangular.Scale

/-! # A common threshold for integer rounding and for every layer count -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

theorem log_lo {t : ℕ} (ht : 2 ≤ t) : 1 ≤ Real.logb 2 t := by
  have h : (2:ℝ) ≤ t := by exact_mod_cast ht
  simpa [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using
    Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) h

theorem bits_hi {t : ℕ} (ht : 2 ≤ t) : bits t ≤ 2*Real.logb 2 t := by
  have hh : 1 ≤ Nat.clog 2 t := by
    exact_mod_cast (show (1:ℝ) ≤ (Nat.clog 2 t:ℝ) from bits_lower ht)
  have he : two (bits t-1) ≤ (t:ℝ) := by
    have hl : two ((Nat.clog 2 t).pred) ≤ (t:ℝ) := by
      rw [tn]
      exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2)
        (show 1 < t by omega)).le
    rwa [Nat.pred_eq_sub_one,Nat.cast_sub hh,Nat.cast_one] at hl
  have hv : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hx := ts.le_iff_le.mp (he.trans_eq (log_id hv).symm)
  linarith [log_lo ht]

theorem late_threshold (A : ℝ) (ha : 0 < A) :
    ∀ᶠ t : ℕ in atTop, 4096*A*(bits t)^2 ≤ (t:ℝ) := by
  let c := 16384*A/(Real.log 2)^2
  have hc := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).pow
    (by decide : 0 < 2)).const_mul_left c
  have hb := tendsto_natCast_atTop_atTop.eventually (hc.bound (by norm_num : (0:ℝ)<1))
  filter_upwards [hb,eventually_ge_atTop 2] with t h ht
  have hn : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  change ‖c * Real.log t ^ 2‖ ≤ 1 * ‖((t:ℝ)^((1:ℝ)/2))^2‖ at h
  rw [one_mul,←Real.sqrt_eq_rpow,Real.sq_sqrt hn,Real.norm_of_nonneg hn] at h
  have hp := (le_abs_self (c * Real.log t ^ 2)).trans (by simpa [Real.norm_eq_abs] using h)
  apply le_trans _ hp
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bits_nonneg t) (bits_hi ht) 2)
    (by positivity : 0 ≤ 4096*A)
  apply hx.trans_eq
  unfold c Real.logb
  ring

def order (t r : ℕ) (A : ℝ) : ℕ := ⌊target t r A⌋₊

theorem scale_all {D A : ℝ} (hd : 0 < D) (ha : 10000 * margin D ^ 2 ≤ A) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → Scale t r (order t r A) D A := by
  have hm : 0 < margin D := by unfold margin; positivity
  filter_upwards [late_threshold A (lt_of_lt_of_le (by positivity) ha),
    eventually_ge_atTop 4096] with t ht h r hr
  exact ⟨h,hr,hd,ha,ht,Nat.floor_le (mul_nonneg (by positivity) (tp _).le),
    Nat.lt_floor_add_one _⟩

end Ramsey.Triangular
