module
public import Ramsey.Unary.Collision
public import Ramsey.Unary.Gain
public import Ramsey.Unary.Exponents

/-! # A stronger rate for the full unordered and single-variable encodings -/
@[expose] public section
noncomputable section
open Real Filter
open scoped Topology
namespace Ramsey.Unary.Pairs

private lemma first {m : ℕ} (hm : 2 ≤ m) :
    ((2^m:ℕ):ℝ)^(3*m) * (1/2:ℝ)^((3*m).choose 2) ≤ 2/(2:ℝ)^m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hl : Large 3 1 (3*m) := by unfold Large; push_cast; constructor <;> linarith
  have hp : (0:ℝ) < m := by linarith
  have he : density 3 (2^m) (3*m) = 1/2 := by
    unfold density
    push_cast
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      show (m:ℝ)*(-3/(3*m)) = -1 by field_simp,
      rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_one,one_div]
  have ht := hl.risk_le (n := 2^m) (by norm_num)
    (by push_cast; exact one_le_pow₀ (by norm_num))
  rw [risk,he] at ht
  push_cast at ht ⊢
  exact le_trans (le_add_of_nonneg_right (by positivity)) ht

private lemma threshold {γ η : ℝ} {m j : ℕ}
    (hη : 0 < η) (hη' : η ≤ 1/2) (hj : 1 ≤ j) (hm : 3*j ≤ m)
    (hr : (4*(j:ℝ))^2 ≤ (2:ℝ)^(η*j))
    (hb : (j:ℝ) + m*(γ*(3*m)) ≤ (4-4*η)*j^2) :
    probability (V := Fin (2^m)) (1/2) (fun R =>
      ¬ Plain (3*m) (2*j) (((2^m:ℕ):ℝ)^(γ*((3*m:ℕ):ℝ))) R) ≤
      2/(2:ℝ)^m + (16*((j:ℝ)/2^j) + 4/2^j) := by
  let s := ((2^m:ℕ):ℝ)^(γ*((3*m:ℕ):ℝ))
  let r := 1/(2:ℝ)^j
  have hs : 0 < s := by unfold s; positivity
  have hp : 0 ≤ r := by unfold r; positivity
  have : NeZero (2^m:ℕ) := ⟨by positivity⟩
  have hn : 4*j ≤ Fintype.card (Fin (2^m)) := by
    rw [Fintype.card_fin]
    exact space hη' hj hm hr
  refine (plain_failure (h := 4*j) (q := 2*j) hn (by omega) (by omega) hs hp
    (show 0 ≤ r/s by positivity) ?_ ?_).trans ?_
  · rw [Fintype.card_fin]
    exact fun _ => small_overlap hη' hm hr
  · rw [Fintype.card_fin]
    exact fun _ => large_overlap hm hr hη hb
  · rw [Fintype.card_fin]
    apply add_le_add (first (m := m) (by omega))
    rw [mul_div_cancel₀ _ hs.ne']
    unfold r
    push_cast
    exact le_of_eq (by ring)

theorem moment : MomentGoal := by
  intro γ hg hg'
  let η := (4-27*γ)/8
  have hη : 0 < η := by unfold η; linarith
  have hη' : η ≤ 1/2 := by unfold η; linarith
  have he : 27*γ < 4-4*η := by unfold η; linarith
  have hdiv : Tendsto (fun m : ℕ => m/3) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (3*b)] with m hm
    omega
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hfrac : Tendsto (fun j : ℕ => (j:ℝ)/2^j) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have ht := (hpow.const_div_atTop 2).add
    (((hfrac.const_mul 16).add (hpow.const_div_atTop 4)).comp hdiv)
  rw [mul_zero,add_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun m =>
    probability_nonneg (by norm_num) (by norm_num) _) ?_ ht
  filter_upwards [eventually_ge_atTop (3:ℕ), hdiv.eventually (room hη),
    hdiv.eventually (surplus hg he)] with m hm hr hb
  exact threshold hη hη' (by omega) (by omega) hr (hb m (by omega))

end Ramsey.Unary.Pairs
