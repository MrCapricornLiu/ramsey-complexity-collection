module
public import Ramsey.CoreSpaceScale.Goal

/-! # Deterministic consequences of the bucket lower bound -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreSpaceScale

open ReserveJanson Filter Topology

variable {m q : ℕ} {a σ : ℝ}

theorem full_bound (hm : 1 ≤ m) (hq : (2:ℝ)^m ≤ 6*m*q) :
    8*(m:ℝ)^2*fullSize m 48 3 ≤ q := by
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  unfold fullSize
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ 8*(m:ℝ)^2 by positivity)]

theorem residual_bound (hm : 1 ≤ m) (hq : (2:ℝ)^m ≤ 6*m*q)
    (hc : 48*(m:ℝ)^3 ≤ (2:ℝ)^(a*(m:ℝ))) :
    8*(m:ℝ)^2 * (2:ℝ)^((1-a)*(m:ℝ)) ≤ q := by
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show 0 < 6*(m:ℝ) by positivity)
  calc
    _ = 48*(m:ℝ)^3 * (2:ℝ)^((1-a)*(m:ℝ)) := by ring
    _ ≤ (2:ℝ)^(a*(m:ℝ)) * (2:ℝ)^((1-a)*(m:ℝ)) := by gcongr
    _ = (2:ℝ)^m := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), show a*m+(1-a)*m = (m:ℝ) by ring,
        Real.rpow_natCast]
    _ ≤ _ := hq

theorem inverse_bound (hm : 1 ≤ m) (ha : a ≤ 1/8) (hs : σ ≤ 1/8)
    (hr : 8*(m:ℝ)^2 * (2:ℝ)^((1-a)*(m:ℝ)) ≤ q) :
    1/(q:ℝ) ≤ (2:ℝ)^(-2*σ*(m:ℝ)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 1 ≤ 8*(m:ℝ)^2 := by nlinarith only [hm']
  have h₂ : 2*σ*m ≤ (1-a)*m := mul_le_mul_of_nonneg_right
    (by linarith only [ha,hs]) (Nat.cast_nonneg _)
  have h₃ := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h₂).trans
    ((le_mul_of_one_le_left (by positivity) h₁).trans hr)
  rw [one_div, neg_mul, neg_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h₃

theorem label_bound {L k : ℕ} (hl : (L:ℝ)^k ≤ (2:ℝ)^(a*(m:ℝ)))
    (hr : 8*(m:ℝ)^2 * (2:ℝ)^((1-a)*(m:ℝ)) ≤ q) :
    8*(m:ℝ)^2*(L:ℝ)^k*localFloor m a ≤ q := by
  unfold localFloor
  calc
    _ ≤ 8*(m:ℝ)^2*(2:ℝ)^(a*(m:ℝ))*(2:ℝ)^((1-2*a)*(m:ℝ)) := by gcongr
    _ = 8*(m:ℝ)^2*(2:ℝ)^((1-a)*(m:ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 2
      ring
    _ ≤ _ := hr

end Ramsey.CoreSpaceScale
