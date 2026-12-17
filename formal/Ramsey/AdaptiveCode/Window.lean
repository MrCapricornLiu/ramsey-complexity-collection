module
public import Ramsey.AdaptiveCode.WindowGoal
public import Ramsey.AdaptiveCode.Scale

/-! # A constant geometric weight and a quadratic number of steps

Choose the slope of d to meet both the feature budget and Q² d ≤ r.
Then t = d² needs no further rounding. The estimate m ≤ b d controls
the row cost linearly in d and the full grid cost quadratically in d.
-/

@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.AdaptiveCode
namespace Window

variable {m r d : ℕ} {b B c z : ℝ}

private theorem two_exp : (2:ℝ) ≤ exp 1 := by
  linarith [add_one_le_exp 1]

private theorem pow_exp (n : ℕ) : (2:ℝ)^n ≤ exp n := by
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) two_exp n

theorem small_weight (hB : 4 ≤ B) : exp (-B) ≤ 1/4 := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp B])

theorem row_estimate (hm : (1:ℝ) ≤ m) (hr : (r:ℝ) ≤ m)
    (hd : (m:ℝ) ≤ b*d) (hB : 260*b ≤ B) :
    ((3*m:ℕ):ℝ) * (2:ℝ)^(256*r) * exp (-B)^d ≤ 1/2 := by
  have hk : ((3*m:ℕ):ℝ) ≤ exp ((3*m:ℕ):ℝ) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hk (pow_exp (256*r)) (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add]
  refine le_trans (b := exp (-1)) (exp_le_exp.mpr ?_) ?_
  · push_cast
    linarith only [hm,hr,hd,mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg d)]
  · rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) two_exp

theorem grid_estimate (hr : (r:ℝ) ≤ m) (hd : (m:ℝ) ≤ b*d)
    (hB : 1 + 768*b^2 ≤ B) (hz : exp (-B) ≤ 1/4) :
    exp (-B)^(d^2) * ((2:ℝ)^(256*r))^(3*m) ≤
      exp (-(exp (-B)*((d^2:ℕ):ℝ))/2) := by
  have hsq : (m:ℝ)^2 ≤ b^2 * (d:ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hd 2
  have hrm : (r:ℝ)*m ≤ (m:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  rw [← pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_exp (256*r*(3*m))) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hB (sq_nonneg (d:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hz (sq_nonneg (d:ℝ))
  linarith only [hsq,hrm,h₁,h₂,sq_nonneg (d:ℝ)]

theorem growth (hd : (m:ℝ) ≤ b*d) (hc : 0 < c) (hcb : c*b^2 = z/4)
    (hm : 2 ≤ c*(m:ℝ)^2) :
    4 * (2:ℝ)^(c*(m:ℝ)^2) ≤ exp (z*((d^2:ℕ):ℝ)/2) := by
  have hsq : (m:ℝ)^2 ≤ b^2 * (d:ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hd 2
  have h₁ : c*(m:ℝ)^2 ≤ z/4*(d:ℝ)^2 := by
    rw [← hcb,mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq hc.le
  have h₄ : (4:ℝ) ≤ exp 2 := by
    have h := pow_exp 2
    norm_num at h
    exact h
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,Nat.cast_pow]
  have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hm,h₁,mul_le_mul_of_nonneg_right hlog (show 0 ≤ c*(m:ℝ)^2 by positivity)]

end Window

theorem window : WindowGoal := by
  intro ε δ hε hε' hδ w Q hw hQ
  have hw' : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hQ' : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hr : 0 < rate ε := by unfold rate; positivity
  let a := min (δ/w) (rate ε/(Q:ℝ)^2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haw : a*w ≤ δ := (le_div_iff₀ hw').mp (min_le_left _ _)
  have haQ : a*(Q:ℝ)^2 ≤ rate ε :=
    (le_div_iff₀ (sq_pos_of_pos hQ')).mp (min_le_right _ _)
  let b := 2/a
  have hb : 0 < b := by unfold b; positivity
  let B := 4 + 260*b + 768*b^2
  let z := exp (-B)
  let c := z / (4*b^2)
  have hz : 0 < z := exp_pos _
  have hc : 0 < c := by unfold c; positivity
  have hcb : c*b^2 = z/4 := by unfold c; field_simp
  have hsmall : z ≤ 1/4 := Window.small_weight (by unfold B; nlinarith [sq_nonneg b])
  refine ⟨c,hc,?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (max b (2/c))
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1, scaleOK hε hε'] with m hm hm₁ hs
  have hbig : max b (2/c) < (m:ℝ) := hM.trans_le (by exact_mod_cast hm)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm₁
  have ham : 2 < m*a := (div_lt_iff₀ ha).mp ((le_max_left _ _).trans_lt hbig)
  have hcm : 2 < m*c := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hbig)
  let d := ⌊a*m⌋₊
  have hd : (d:ℝ) ≤ a*m := Nat.floor_le (by positivity)
  have hd' : (m:ℝ) ≤ b*d := by
    unfold b
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    have hf : a*m < (d:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [ham,hf]
  have hcost : d*w ≤ ⌊δ*m⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hd hw'.le,
      mul_le_mul_of_nonneg_right haw (Nat.cast_nonneg m)]
  have hstep : Q^2*d ≤ scale ε m := by
    have h : (Q:ℝ)^2*d ≤ scale ε m := by
      linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (Q:ℝ)),
        mul_le_mul_of_nonneg_right haQ (Nat.cast_nonneg m),hs.lo]
    exact_mod_cast h
  have hrm : (scale ε m:ℝ) ≤ m := by
    have := hs.m_ge
    exact_mod_cast (show scale ε m ≤ m by omega)
  refine ⟨d,d^2,z,hcost,⟨hz,hsmall,?_,?_,?_⟩,?_⟩
  · calc
      _ = 2*(Q^2*d)*d := by ring
      _ ≤ 16*scale ε m*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hstep)
  · exact Window.row_estimate hm' hrm hd' (by unfold B; linarith [sq_nonneg b])
  · exact Window.grid_estimate hrm hd' (by unfold B; linarith) hsmall
  · apply Window.growth hd' hc hcb
    linarith only [hcm,mul_le_mul_of_nonneg_left hm' (show 0 ≤ c*m by positivity)]

end Ramsey.AdaptiveCode
