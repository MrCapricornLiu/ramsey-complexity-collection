module
public import Ramsey.Unary.RobustOrderPacking
public import Ramsey.Unary.Exponents

/-! # Uniform ordered lower bounds after arbitrary admissible edge edits -/
@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.Unary

private lemma robust_pool_size {n k : ℕ} (hk : 0 < k) (hn : 24*k ≤ n) :
    24*k*(n/(24*k)) ≤ n ∧ n ≤ 48*(n/(24*k))*k := by
  have hp : 0 < 24*k := by omega
  refine ⟨Nat.mul_div_le _ _, ?_⟩
  have hu : n < 24*k*(n/(24*k)+1) :=
    (Nat.div_lt_iff_lt_mul hp).mp (by omega) |>.trans_eq (mul_comm _ _)
  have hpos : 1 ≤ n/(24*k) := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hn)
  have hbase := Nat.le_mul_of_pos_right (24*k) hpos
  rw [show 48*(n/(24*k))*k = 2*(24*k*(n/(24*k))) by ring]
  rw [Nat.mul_add, Nat.mul_one] at hu
  omega

/-- The spare quota covers the union of losses at all vertices in a single test.
Taking the floor in the degree cap lets us compare integer capacities directly. -/
private lemma robust_quota {n k a : ℕ} {α d z ε : ℝ}
    (hα : 2 < α) (hd : 0 < d) (hd' : d ≤ 1) (hn : 1 ≤ (n:ℝ))
    (hk : Large α d k) (hkn : (k:ℝ) ≤ (n:ℝ)^z) (ha : (n:ℝ) ≤ 12*(a:ℝ)*(n:ℝ)^z)
    (hgap : 768 ≤ (n:ℝ)^(ε-2*z-d)) :
    (2*level α d k-2)*orderLossCap n ε ≤ quota a (2*level α d k-2) (density α n k) := by
  have hp : (0:ℝ) < n := by linarith
  have hw : ((2*level α d k-2:ℕ):ℝ) ≤ 2*(n:ℝ)^z := by
    have hq := (hk.level_range hα hd').2
    have hw' : ((2*level α d k-2:ℕ):ℝ) ≤ 2*(k:ℝ) := by
      exact_mod_cast (show 2*level α d k-2 ≤ 2*k by omega)
    linarith
  have hL : (orderLossCap n ε : ℝ) ≤ 4*(n:ℝ)^(1-ε) := Nat.floor_le (by positivity)
  have hscale : 64 * (n:ℝ)^z * (n:ℝ)^(1-ε) ≤ (a:ℝ)*(n:ℝ)^(-d) := by
    apply le_of_mul_le_mul_right _ (show 0 < 12*(n:ℝ)^z by positivity)
    calc
      _ = 768 * ((n:ℝ)^z * (n:ℝ)^(1-ε) * (n:ℝ)^z) := by ring
      _ ≤ (n:ℝ)^(ε-2*z-d) * ((n:ℝ)^z * (n:ℝ)^(1-ε) * (n:ℝ)^z) := by gcongr
      _ = (n:ℝ) * (n:ℝ)^(-d) := by
        simp only [← rpow_add hp]
        rw [show ε-2*z-d + (z+(1-ε)+z) = 1 + -d by ring, rpow_add hp, rpow_one]
      _ ≤ 12*(a:ℝ)*(n:ℝ)^z * (n:ℝ)^(-d) := by gcongr
      _ = _ := by ring
  unfold quota
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have hcost := mul_le_mul hw hL (by positivity) (by positivity)
  have hpower := mul_le_mul_of_nonneg_left (hk.power hα hd hn) (Nat.cast_nonneg (α := ℝ) a)
  linarith

/-- One event for all edited graphs and all orders throughout the admissible range. -/
theorem robust_range : RobustRangeGoal := by
  intro α b c d ε hα hb hc hd he hε hε'
  obtain ⟨z, hcz, hzu⟩ := exists_between
    (show c < min ((1-b-d)/2) ((ε-d)/2) from lt_min (by linarith) (by linarith))
  obtain ⟨hz₁, hz₂⟩ := lt_min_iff.mp hzu
  have hz := hc.trans hcz.le
  have hz' : 0 < ε-2*z-d := by linarith
  have hfour := ((tendsto_rpow_atTop (sub_pos.mpr hcz)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4:ℝ))
  have hgap := ((tendsto_rpow_atTop hz').comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (768:ℝ))
  filter_upwards [make_room hα hb hd hz hz (by linarith), hfour, hgap] with n hn h4 h768
  change 4 ≤ (n:ℝ)^(z-c) at h4
  change 768 ≤ (n:ℝ)^(ε-2*z-d) at h768
  have hp : (0:ℝ) < n := by linarith [hn.1]
  have hn1 : (1:ℝ) ≤ n := by linarith [hn.1]
  intro k hk hkn
  have hk4 : 4*(k:ℝ) ≤ (n:ℝ)^z := calc
    _ ≤ (n:ℝ)^(z-c) * (n:ℝ)^c := mul_le_mul h4 hkn (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add hp, sub_add_cancel]
  have hkz : (k:ℝ) ≤ (n:ℝ)^z := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h24 : 24*k ≤ n := by
    exact_mod_cast (show (24:ℝ)*k ≤ n by linarith [hn.2.1])
  obtain ⟨hs, hl⟩ := robust_pool_size (by exact_mod_cast hk.pos hα) h24
  let a := n/(24*k)
  have ha : (n:ℝ) ≤ 12*(a:ℝ)*(n:ℝ)^z := calc
    _ ≤ 48*(a:ℝ)*k := by exact_mod_cast hl
    _ = 12*(a:ℝ)*(4*(k:ℝ)) := by ring
    _ ≤ _ := by gcongr
  have h := hn.2.2 k a hk hkz ha
  have hbudget := robust_quota hα hd (by linarith) hn1 hk hkz ha h768
  have hroom : Room (Fintype.card (Fin n)) k a (level α d k) (density α n k)
      ((n:ℝ)^(-b)) (price α b d n k) := by simpa only [Fintype.card_fin] using h
  have hu := robust_order_probability (V := Fin n) (ε := ε)
    (by simpa only [Fintype.card_fin] using hs) hroom
    (by simpa only [Fintype.card_fin] using hbudget)
  rw [Fintype.card_fin] at hu
  exact hu.trans (hk.risk_le hα hn1)

end Ramsey.Unary
