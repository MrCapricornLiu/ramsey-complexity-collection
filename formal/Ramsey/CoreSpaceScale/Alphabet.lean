module
public import Ramsey.CoreSpaceScale.Goal

/-! # An exponential integer alphabet of controlled fixed power -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreSpaceScale

open ReserveJanson Filter Topology

theorem alphabet {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8) (k : ℕ) :
    ∃ (ζ : ℝ) (L : ℕ → ℕ), 0 < ζ ∧ ζ < 1 ∧ ∀ᶠ m : ℕ in atTop,
      (2:ℝ)^(ζ*(m:ℝ)) ≤ L m ∧ 0 < L m ∧ (L m:ℝ)^k ≤ (2:ℝ)^(a*(m:ℝ)) := by
  let ζ := a / (2*((k:ℝ)+1))
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz' : ζ < 1 := by
    unfold ζ
    rw [div_lt_iff₀ (by positivity)]
    linarith only [ha', Nat.cast_nonneg (α := ℝ) k]
  have hza : 2*ζ*k ≤ a := by
    have eq : 2*ζ*((k:ℝ)+1) = a := by unfold ζ; field_simp
    linarith only [hz,eq]
  let L (m : ℕ) := ⌈(2:ℝ)^(ζ*(m:ℝ))⌉₊
  refine ⟨ζ,L,hz,hz',?_⟩
  have ht := (tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hz)).eventually_ge_atTop 2
  filter_upwards [ht] with m hm
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hm
  refine ⟨Nat.le_ceil _, Nat.ceil_pos.mpr (by positivity), ?_⟩
  have hL : (L m:ℝ) ≤ (2:ℝ)^(2*ζ*m) := by
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2^(ζ*(m:ℝ)) by positivity)
    rw [show 2*ζ*(m:ℝ) = ζ*m + ζ*m by ring, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    unfold L
    nlinarith only [h,hm]
  refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hL k) ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hza (Nat.cast_nonneg (α := ℝ) m)]

theorem cubic {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, 48*(m:ℝ)^3 ≤ (2:ℝ)^(a*(m:ℝ)) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 3
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)).eventually_le_const
      (show (0:ℝ) < 1/48 by norm_num)
  filter_upwards [h] with m hm
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), div_le_div_iff₀
    (by positivity) (by norm_num), one_mul, mul_comm] at hm
  exact hm

end Ramsey.CoreSpaceScale
