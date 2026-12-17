module
public import Ramsey.Transversal.AsymptoticGoal

/-! # Matching polynomial bounds to all admissible list lengths -/

@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.Transversal.ScalesProof

/-- A single lower cutoff on m suffices for all r with m ≤ p*r.
The fifth power is used to read a fourth-power error bound from Control. -/
theorem range_bounds (p M : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ ∀ r : ℕ, m ≤ p*r →
      M ≤ 2^r ∧ m^2 ≤ 2^r ∧ ((100000*m^5:ℕ):ℝ) ≤ ((2^r:ℕ):ℝ)^b := by
  let q := min b 1
  let C := 100000 * ((p+1:ℕ):ℝ)^5
  have hC : 0 < C := by unfold C; positivity
  have hq : 0 < q := lt_min hb zero_lt_one
  have hx : 1 < (2:ℝ)^q := one_lt_rpow (by norm_num) hq
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 5 hx).eventually
      (gt_mem_nhds (show 0 < 1/C by positivity)))
  filter_upwards [eventually_gt_atTop (p * max R M)] with m hm
  have hm' : 0 < m := (Nat.zero_le _).trans_lt hm
  refine ⟨hm', fun r hr => ?_⟩
  have hr' : max R M ≤ r := by
    by_contra! h
    exact hm.not_ge (hr.trans (Nat.mul_le_mul_left _ h.le))
  have hz : (r:ℝ)^5 / ((2:ℝ)^q)^r < 1/C := hR r ((le_max_left _ _).trans hr')
  rw [div_lt_div_iff₀ (by positivity) hC, one_mul, mul_comm] at hz
  have h₁ : (1:ℝ) ≤ ((2^r:ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow r 2 (by decide)
  have h₂ : ((100000*m^5:ℕ):ℝ) ≤ ((2^r:ℕ):ℝ)^q := calc
    _ ≤ C * (r:ℝ)^5 := by
      unfold C
      rw [mul_assoc, ← mul_pow]
      exact_mod_cast Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left
        (hr.trans (Nat.mul_le_mul_right r (Nat.le_succ p))) 5)
    _ ≤ ((2:ℝ)^q)^r := hz.le
    _ = _ := by push_cast; exact rpow_pow_comm (by norm_num) q r
  refine ⟨((le_max_right _ _).trans hr').trans Nat.lt_two_pow_self.le, ?_,
    h₂.trans (rpow_le_rpow_of_exponent_le h₁ (min_le_left _ _))⟩
  have h₃ := h₂.trans (rpow_le_rpow_of_exponent_le h₁ (min_le_right b 1))
  rw [rpow_one] at h₃
  have h₄ : 100000*m^5 ≤ 2^r := by exact_mod_cast h₃
  exact (Nat.pow_le_pow_right hm' (by decide : 2 ≤ 5)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 100000)).trans h₄)

theorem positions {m : ℕ} (hm : 0 < m) : 3*m ≤ 100000*m^5 := by
  exact Nat.mul_le_mul (by decide) (by
    simpa using Nat.pow_le_pow_right hm (by decide : 1 ≤ 5))

/-- The same parameters control every position count up to n^b.
Applying the bonus inequality at a high count forces a small cut error. -/
theorem accuracy {m r K : ℕ} {κ δ ρ U : ℝ} (hm : 0 < m) (hr : r ≤ m)
    (h : Control (2^r) (100000*m^5) K (bits (2^r)) κ δ ρ U) :
    100000*(m:ℝ)^4*δ < 1 := by
  have hb : bits (2^r) = (r:ℝ) := by
    unfold bits
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow,
      mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have hp := h.m_one
  have ha := h.bonus
  rw [hb] at hp ha
  have hκ := h.pos
  have hrp := zero_lt_one.trans_le hp
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (mul_pos hrp hκ)] at ha
  have ht : κ/32 * ((r:ℝ)*κ) ≤ m :=
    (mul_le_of_le_one_left (by positivity) (by linarith only [h.le])).trans
      ((mul_le_of_le_one_right hrp.le h.le).trans (by exact_mod_cast hr))
  have hρ := h.tol
  have hd : ((100000*m^5:ℕ):ℝ) * (2 * (4*δ)) ≤ m := by
    refine le_trans ?_ (ha.trans ht)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by norm_num)) (by positivity)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  push_cast at hd
  apply lt_of_mul_lt_mul_left _ hm'.le
  linarith only [hd, hm']

end Ramsey.Transversal.ScalesProof
