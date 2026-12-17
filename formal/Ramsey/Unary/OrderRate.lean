module
public import Ramsey.Unary.Any
public import Ramsey.Unary.Half
public import Ramsey.Unary.RobustOrder

/-! # Optimizing the rate with a graph-dependent order -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

namespace OrderRate
private lemma dyadic {m : ℕ} (hm : 1 ≤ m) : density 3 (2^m) (3*m) = 1/2 := by
  unfold density
  push_cast
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    show (m:ℝ)*(-3/(3*m)) = -1 by field_simp,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_one,one_div]

private lemma large_positions {d : ℝ} (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, Large 3 d (3*m) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/d)),
    eventually_ge_atTop (2:ℕ)] with m hm h2
  have ha := (div_le_iff₀ hd).mp hm
  have h2' : (2:ℝ) ≤ m := by exact_mod_cast h2
  unfold Large
  push_cast
  constructor <;> linarith

private lemma dyadic_cost {γ b d : ℝ} (he : γ < b*d/6) :
    ∀ᶠ m : ℕ in atTop,
      ((2^m:ℕ):ℝ)^(γ*((3*m:ℕ):ℝ)) ≤ price 3 b d (2^m) (3*m) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ))
  have ht' := (tendsto_rpow_atTop (sub_pos.mpr he)).comp
    (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [ht'.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℕ)]
    with m hm hm'
  let n : ℕ := 2^m
  let k : ℕ := 3*m
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; exact Nat.one_le_pow _ _ (by decide))
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  have hp : (0:ℝ) < n := by linarith
  change (n:ℝ)^(γ*k) ≤ (n:ℝ)^(b*d*k/(2*3))/2
  change 2 ≤ (n:ℝ)^(b*d/6-γ) at hm
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul_of_nonneg_left hm (rpow_pos_of_pos hp _).le)
  rw [← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le h1
  nlinarith


private lemma size {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ((3*m:ℕ):ℝ) ≤ ((2^m:ℕ):ℝ)^c := by
  have hp : 1 < (2:ℝ)^c := one_lt_rpow (by norm_num) hc
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 1 hp).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))] with m hm
  rw [pow_one,div_lt_iff₀ (by positivity)] at hm
  push_cast
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (m:ℝ), rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem ordered_half : OrderedHalfGoal := by
  intro ε γ hε hε' hγ h
  let l := min ε (1/2)
  let b := 1 - l
  have hl : l ≤ 1/2 := min_le_right ..
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨d,hd,hl'⟩ := exists_between ((div_lt_iff₀ hb).mpr
    (show 6*γ < l*b by unfold l b; change 6*γ < l*(1-l); change γ < l*(1-l)/6 at h; linarith))
  have hd' : 0 < d := lt_trans (by positivity) hd
  have he : γ < b*d/6 := by linarith [(div_lt_iff₀ hb).mp hd]
  let c := (l-d)/4
  have hc : 0 < c := by unfold c; linarith
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ))
  have hh := robust_range 3 b c d ε (by norm_num) hb hc.le hd' (by unfold c b; linarith)
    (by unfold c; linarith [show l ≤ ε from min_le_left ..]) hε'
  refine ⟨d,hd',hl',?_,?_⟩
  · unfold b at he
    nlinarith
  filter_upwards [eventually_ge_atTop (1:ℕ), size hc, large_positions hd',
    dyadic_cost he, ht.eventually hh] with m hm hlog hL hcost hR
  specialize hR _ hL hlog
  rw [dyadic hm] at hR
  refine (limit_probability (by norm_num) (by norm_num) ?_).trans hR
  intro R hbad hw
  exact hbad ⟨hw.1,fun H hH o => (hw.2 H hH o).weaken hcost⟩

end OrderRate

end Ramsey.Unary
