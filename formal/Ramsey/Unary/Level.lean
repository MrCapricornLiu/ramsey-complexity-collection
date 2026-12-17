module
public import Ramsey.Unary.AdditionsGoal
public import Ramsey.Unary.DeletedRate

/-! # A first moment at the charged level -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

open scoped Topology
namespace Pairs
variable {V : Type} [Fintype V] [LinearOrder V]

lemma many_level (q : ℕ) {s : ℝ} (hs : 0 < s) :
    probability (V := V) (1/2) (fun R => s ≤ ((cliques R q).card:ℝ)) ≤
    mean (Fintype.card V) q / s := by
  rw [← half_rate,probability_rate, le_div_iff₀ hs,expect_mul,← Z_mean (V:=V)]
  refine expect_le_expect fun g _ => ?_
  change flag (s ≤ Z q g)*s ≤ Z q g
  unfold flag
  split
  · simpa
  · rw [zero_mul]
    exact Nat.cast_nonneg _

private lemma factorial_cost (q : ℕ) : 2^q ≤ 2*q.factorial := by
  induction q with
  | zero => decide
  | succ q ih =>
    by_cases h : q = 0
    · subst q; decide
    rw [pow_succ,Nat.factorial_succ]
    have : 2 ≤ q+1 := by omega
    nlinarith [Nat.mul_le_mul_right q.factorial this]

lemma level_ratio {m j : ℕ} (hj : 3*j ≤ m) :
    mean (2^m) (2*j) / ((2^m:ℕ):ℝ)^((4/27:ℝ)*((3*m:ℕ):ℝ)) ≤ 2/(2:ℝ)^j := by
  have hb : (0:ℝ) < 2 := by norm_num
  let q := 2*j
  have hc : mean (2^m) q ≤
      (((2^m:ℕ):ℝ)^q / ((2:ℝ)^q/2)) * (1/2:ℝ)^(q.choose 2) := by
    unfold mean base
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (Nat.choose_le_pow_div q _).trans ?_
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [div_le_iff₀' (by norm_num : (0:ℝ)<2)]
    exact_mod_cast factorial_cost q
  refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
  have ht : 3*(j:ℝ) ≤ m := by exact_mod_cast hj
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have hq : (q:ℝ) = 2*j := by simp [q]
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,one_div,inv_pow, ← div_eq_mul_inv,
    ← rpow_natCast (2:ℝ) (m*q), ← rpow_natCast (2:ℝ) q,← rpow_natCast (2:ℝ) (q.choose 2),
    ← rpow_natCast_mul hb.le,← rpow_natCast (2:ℝ) j]
  conv_lhs => lhs; lhs; rhs; rhs; rw [← rpow_one (2:ℝ)]
  conv_rhs => lhs; rw [← rpow_one (2:ℝ)]
  rw [← rpow_sub hb,← rpow_sub hb,← rpow_sub hb,← rpow_sub hb,← rpow_sub hb,
    Nat.cast_choose_two,Nat.cast_mul,hq]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 4*(m:ℝ)-6*j by linarith)]

theorem level : LevelGoal := by
  have hdiv : Tendsto (fun m : ℕ => m/3) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (3*b)] with m hm
    omega
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 2
  have ht := hp.add (hp.comp hdiv)
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun m =>
    probability_nonneg (by norm_num) (by norm_num) _) ?_ ht
  filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
  refine (split_probability (by norm_num) (by norm_num) (fun _ _ _ h => h)).trans
    (add_le_add ((clique_probability (by norm_num) (by norm_num) _).trans ?_)
      ((many_level _ (by positivity)).trans ?_))
  · rw [Fintype.card_fin]; exact risk_first hm
  rw [Fintype.card_fin]; exact level_ratio (by omega)

end Pairs

end Ramsey.Unary
