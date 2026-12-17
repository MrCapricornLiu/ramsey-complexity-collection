module
public import Ramsey.Unary.DeletedRate

/-! # The same unrestricted-order exponent survives all sparse deletions -/
@[expose] public section
noncomputable section
open Real Filter
open scoped Topology
namespace Ramsey.Unary.Pairs

private lemma rate_bound {ε η γ : ℝ} {m j : ℕ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hη : 0 < η) (he : 2*η ≤ ε) (hj : 2 ≤ j) (hj' : 6 ≤ ε*j)
    (hm : 3*j ≤ m) (hm' : m ≤ 3*j+2) (hr : (4*(j:ℝ))^2 ≤ (2:ℝ)^(η*j))
    (hb : (j:ℝ) + m*(γ*(3*m)) ≤ (4-4*η)*j^2) :
    probability (V := Fin (2^m)) (1/2) (fun R =>
      ¬ Robust ε (3*m) (2*j) (((2^m:ℕ):ℝ)^(γ*((3*m:ℕ):ℝ))) R) ≤
      2/(2:ℝ)^m + (40*((j:ℝ)/(2^ε)^j) + 10/(2^ε)^j) := by
  let s := ((2^m:ℕ):ℝ)^(γ*((3*m:ℕ):ℝ))
  let r := 1/((2:ℝ)^ε)^j
  let u := weight (2^m) ε
  have hs : 0 < s := by unfold s; positivity
  have hp : 0 < r := by unfold r; positivity
  have hu : 1 ≤ u := by
    unfold u weight
    push_cast
    exact one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith)
  have hu' : 0 < u := by linarith
  have : NeZero (2^m:ℕ) := ⟨by positivity⟩
  have hn : 4*j ≤ Fintype.card (Fin (2^m)) := by
    rw [Fintype.card_fin]
    exact space (by linarith) (by omega) hm hr
  refine (robust_failure (h := 4*j) (q := 2*j) hn (by omega) (by omega) hs
    (show 0 ≤ r/u by positivity) (show 0 ≤ r/s by positivity) ?_ ?_).trans ?_
  · rw [Fintype.card_fin]
    exact fun _ => low_pair hε hε' he hj hj' hm hm' hr
  · rw [Fintype.card_fin]
    intro t ht ht'
    refine (large_overlap hm hr hη hb ht ht').trans ?_
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) ?_) hs.le
    exact pow_le_pow_left₀ (by positivity) (rpow_le_self_of_one_le (by norm_num) hε') j
  · rw [Fintype.card_fin]
    apply add_le_add (risk_first (m := m) (by omega))
    have hw : 2 * (r/u) + 4*u*(r/u) + 4*s*(r/s) ≤ 10*r := by
      rw [mul_assoc 4 u, mul_div_cancel₀ _ hu'.ne',mul_assoc 4 s, mul_div_cancel₀ _ hs.ne']
      linarith [div_le_self hp.le hu]
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ ((4*j:ℕ):ℝ)+1)).trans ?_
    unfold r
    push_cast
    exact le_of_eq (by ring)

theorem robust : RobustGoal := by
  intro ε γ hε hε' hg hg'
  let η := min (ε/2) ((4-27*γ)/8)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have he : 2*η ≤ ε := by linarith [show η ≤ ε/2 from min_le_left ..]
  have he' : 27*γ < 4-4*η := by linarith [show η ≤ (4-27*γ)/8 from min_le_right ..]
  have hdiv : Tendsto (fun m : ℕ => m/3) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (3*b)] with m hm
    omega
  have hr : 1 < (2:ℝ)^ε := one_lt_rpow (by norm_num) hε
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hfrac : Tendsto (fun j : ℕ => (j:ℝ)/(2^ε)^j) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have ht := (hpow.const_div_atTop 2).add (((hfrac.const_mul 40).add
    ((tendsto_pow_atTop_atTop_of_one_lt hr).const_div_atTop 10)).comp hdiv)
  rw [mul_zero,add_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun m =>
    probability_nonneg (by norm_num) (by norm_num) _) ?_ ht
  filter_upwards [eventually_ge_atTop (6:ℕ), hdiv.eventually (room hη),
    hdiv.eventually (surplus hg he'),
    hdiv.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6/ε)))]
    with m hm hroom hb hj
  exact rate_bound hε hε' hη he (by omega) ((div_le_iff₀' hε).mp hj)
    (by omega) (by omega) hroom (hb m (by omega))

end Ramsey.Unary.Pairs
