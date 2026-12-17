module
public import Ramsey.CoreTailScale.Goal

/-! # Absorbing linear factors and the fixed number of exceptional draws -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreTailScale

open CoreMix ReserveJanson Filter Topology

theorem linear_le {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C*m ≤ (2:ℝ)^(a*(m:ℝ)) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by positivity : (0:ℝ) ≤ 2^(-a))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha))).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with m hm
  have h' : C*((m:ℝ)^1 * ((2:ℝ)^(-a))^m) < 1 := hm
  rw [pow_one, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), neg_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc, ← div_eq_mul_inv,
    div_lt_iff₀ (by positivity), one_mul] at h'
  exact h'.le

theorem overheads {a : ℝ} (ha : 0 < a) (r : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((3*m:ℕ):ℝ)+1 ≤ (2:ℝ)^(a*(m:ℝ)) ∧
      4*(2:ℝ)^r ≤ (2:ℝ)^(a*(m:ℝ)) ∧ 3 ≤ (2:ℝ)^(a*(m:ℝ)^2) := by
  filter_upwards [eventually_ge_atTop 1, linear_le ha 4, linear_le ha (4*2^r)]
    with m hm h₁ h₂
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨?_,(le_mul_of_one_le_right (by positivity) hm').trans h₂,?_⟩
  · push_cast
    linarith only [hm',h₁]
  · have h : 3 ≤ (2:ℝ)^(a*m) := by linarith only [hm',h₁]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hm' (by decide : 2 ≠ 0)) ha.le))

theorem limit_bound {a : ℝ} {m r : ℕ} {b : Budget}
    (hη : (1+b.η)^(3*m) ≤ 2) (hh : b.all.height = 2*(2:ℝ)^(4*a*(m:ℝ)))
    (hr : b.all.exceptions = r) (ho : 4*(2:ℝ)^r ≤ (2:ℝ)^(a*(m:ℝ))) :
    b.all.limit (3*m) b.η ≤ (2:ℝ)^(5*a*(m:ℝ)) := by
  unfold Test.limit
  rw [hh,hr]
  calc
    _ ≤ 2*(2:ℝ)^(4*a*m)*2*2^r := by gcongr
    _ = 4*(2:ℝ)^r*(2:ℝ)^(4*a*m) := by ring
    _ ≤ (2:ℝ)^(a*m)*(2:ℝ)^(4*a*m) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring

end Ramsey.CoreTailScale
