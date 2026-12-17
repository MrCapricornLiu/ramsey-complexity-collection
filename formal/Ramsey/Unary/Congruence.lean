module
public import Ramsey.Unary.Residue
public import Ramsey.Unary.Gain

/-! # After sparse edits the vertex equations still have solutions modulo every small prime -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

open scoped Topology
namespace Pairs
variable {m t : ℕ} {ε : ℝ}

lemma overlap_half (_hε : 0 < ε) (hε' : ε ≤ 1) (hm : 8 ≤ m)
    (he : 4 ≤ ε*m)
    (hr : (4*(m:ℝ))^2 ≤ (2:ℝ)^((ε/8)*m)) (ht : 2 ≤ t) (ht' : t ≤ 3*m/2) :
    factor (2^m) (3*m/2) t ≤ (1 / ((2:ℝ)^(ε/2))^m) / weight (2^m) ε := by
  have ht₁ : (2:ℝ) ≤ t := by exact_mod_cast ht
  have ht₂ : 2*(t:ℝ) ≤ 3*m := by exact_mod_cast (show 2*t ≤ 3*m by omega)
  have hm₁ : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 ≤ (m:ℝ) - ε/8*m - ((t:ℝ)+1)/2 := by nlinarith
  have hv := mul_nonneg (sub_nonneg.mpr ht₁) hn
  have hr' : (((3*m/2:ℕ):ℝ))^2 ≤ (2:ℝ)^((ε/8)*m) :=
    (pow_le_pow_left₀ (by positivity) (show ((3*m/2:ℕ):ℝ) ≤ 4*m by
      exact_mod_cast (show 3*m/2 ≤ 4*m by omega)) 2).trans hr
  unfold factor weight
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hr'
      (by positivity : (0:ℝ) ≤ 2^m)) t) (by positivity)) ?_
  have hp : (0:ℝ) < 2 := by norm_num
  rw [← rpow_mul_natCast hp.le (ε/2),one_div,← rpow_neg hp.le,← rpow_natCast_mul hp.le,
    ← rpow_natCast (2:ℝ) m,← rpow_sub hp,← rpow_mul_natCast hp.le,
    ← rpow_natCast (2:ℝ) (t.choose 2),← rpow_add hp,Nat.cast_choose_two,← rpow_sub hp]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith

theorem small_characteristic : SmallCharGoal := by
  intro ε hε hε'
  have hp : 1 < (2:ℝ)^(ε/2) := one_lt_rpow (by norm_num) (by linarith)
  have hfrac : Tendsto (fun j : ℕ => (j:ℝ)/((2:ℝ)^(ε/2))^j) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hp
  have ht := (hfrac.const_mul 12).add ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 4)
  rw [mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun m =>
    probability_nonneg (by norm_num) (by norm_num) _) ?_ ht
  filter_upwards [eventually_ge_atTop (8:ℕ), room (show 0 < ε/8 by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/ε))] with m hm hr hj
  have hn : 3*m/2 ≤ Fintype.card (Fin (2^m)) := by
    rw [Fintype.card_fin]
    have h : m ≤ 2^(m-1) := by have := Nat.lt_two_pow_self (n:=m-1); omega
    have h' : 2*m ≤ 2^m := by
      calc
        _ ≤ 2*2^(m-1) := by omega
        _ = 2^m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  let z := 1/((2:ℝ)^(ε/2))^m
  let w := weight (2^m) ε
  have hw : 1 ≤ w := by
    unfold w weight
    push_cast
    exact one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith)
  have hw' : 0 < w := by linarith
  have hz : 0 < z := by unfold z; positivity
  refine (small_failure hn le_rfl (show 0 ≤ z/w by positivity) ?_).trans ?_
  · rw [Fintype.card_fin]
    exact fun _ => overlap_half hε hε' hm ((div_le_iff₀' hε).mp hj) hr
  rw [Fintype.card_fin]
  have hb : 2*(z/w) + 2*w*(z/w) ≤ 4*z := by
    rw [mul_assoc 2 w, mul_div_cancel₀ _ hw'.ne']
    linarith [div_le_self hz.le hw]
  refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
  have h₀ : ((3*m/2:ℕ):ℝ) ≤ 3*m := by exact_mod_cast (show 3*m/2 ≤ 3*m by omega)
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_left h₀ 1) (by positivity)) ?_
  unfold z
  exact le_of_eq (by ring)

end Pairs

end Ramsey.Unary
