module
public import Ramsey.Channel.Orbit
public import Ramsey.Threshold.Influence

/-! # An area bound and a rapid transition from stabilizer orbits -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

open Real
variable {I : Type} [Fintype I] [DecidableEq I]
variable {C : Code I} {κ e p : ℝ}

def exit (C : Code I) (i : I) (p : ℝ) := prob p (extrinsic C i)
def rate (C : Code I) (i : I) (p : ℝ) := ∑ j, influence p (extrinsic C i) j

theorem exit_deriv (C : Code I) (i : I) (p : ℝ) :
    HasDerivAt (exit C i) (rate C i p) p :=
  prob_derivative _ (extrinsic_mono C i) p

theorem exit_mono (C : Code I) (i : I) :
    MonotoneOn (exit C i) (Set.Icc 0 1) :=
  prob_monotone _ (extrinsic_mono C i)

theorem exit_mem (C : Code I) (i : I) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    exit C i p ∈ Set.Icc (0:ℝ) 1 := prob_bounds hp _

theorem speed (i : I) (hk : 0 < κ) (hm : Many C (κ * exp κ))
    (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    κ * exit C i p * (1 - exit C i p) ≤ rate C i p := by
  let b := exp (-κ)
  have hb : 0 < b := exp_pos _
  by_cases h : ∀ j, influence p (extrinsic C i) j ≤ b
  · have hl : p*(1-p)*κ ≤ p*(1-p)*log (1/b) + FS.coeff p := by
      simp [b,one_div,log_inv,log_exp,FS.coeff_nonneg]
    simpa only [exit,rate,mul_assoc,mul_comm,mul_left_comm] using
      FS.boolean_bound hp.1 hp.2 hb hl h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hj' : j ≠ i := by
    intro he
    rw [he,self_ignored] at hj
    exact hj.not_ge hb.le
  have h₀ := Set.Ioo_subset_Icc_self hp
  have hx := exit_mem C i h₀
  calc
    _ ≤ κ * exit C i p := mul_le_of_le_one_right
      (mul_nonneg hk.le hx.1) (sub_le_self _ hx.1)
    _ ≤ κ := mul_le_of_le_one_right hk.le hx.2
    _ = κ * exp κ * b := by simp [b,exp_neg]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hj.le (by positivity)).trans (hm.le_sum h₀ i j hj')

theorem Moves.sum {C : Code I} (h : Moves C) (i : I) (p : ℝ) :
    ∑ j, prob p (extrinsic C j) = Fintype.card I * exit C i p := by
  calc
    _ = ∑ _j : I, exit C i p := sum_congr rfl (fun j _ => h.same p j i)
    _ = _ := by simp

def integral (C : Code I) (p : ℝ) := avg p (amount C) / Fintype.card I

theorem Moves.area {C : Code I} (h : Moves C) (i : I) (p : ℝ) :
    HasDerivAt (integral C) (exit C i p) p := by
  have hn : (Fintype.card I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hd := (area_deriv C p).div_const (Fintype.card I : ℝ)
  rw [h.sum i,mul_div_cancel_left₀ _ hn] at hd
  exact hd

omit [DecidableEq I] in
theorem area_nonneg (C : Code I) (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ integral C p :=
  div_nonneg (sum_nonneg (fun x _ => mul_nonneg (nonnegative hp x)
    (by unfold amount; positivity))) (by positivity)

theorem bounded (i : I) (hk : 0 < κ) (hm : Many C (κ * exp κ)) (hv : Moves C)
    (he : 0 < e) (he' : e ≤ 1/8) (hke : 4 ≤ κ * e)
    (hr : (finrank K C : ℝ) / Fintype.card I ≤ 1/2 - 4*e) :
    exit C i (1/2 + 3*e) < 1/2 := by
  let a := (1:ℝ)/2 + 3*e
  have ha : a ∈ Set.Ioo (0:ℝ) 1 := ⟨by unfold a; linarith, by unfold a; linarith⟩
  by_contra! hn
  let F := fun x => integral C x + 2/κ * exit C i x
  let D := fun x => exit C i x + 2/κ * rate C i x
  have hd (x) : HasDerivAt F (D x) x := (hv.area i x).add ((exit_deriv C i x).const_mul _)
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope F D ha.2
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hx' : x ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.1.trans hx.1,hx.2⟩
  have h₁ : 1/2 ≤ exit C i x := hn.trans <|
    exit_mono C i (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hx') hx.1.le
  have h₂ := (exit_mem C i (Set.Ioo_subset_Icc_self hx')).2
  have h₃ : 1 ≤ D x := by
    have h₄ : κ * (1 - exit C i x) ≤ 2 * rate C i x := by
      have hf := mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr h₁)) (sub_nonneg.mpr h₂)
      nlinarith [speed i hk hm hx']
    unfold D
    field_simp
    linarith
  rw [h,le_div_iff₀ (by linarith [ha.2] : 0 < 1-a),one_mul] at h₃
  have h₅ : 0 ≤ F a := add_nonneg (area_nonneg _ (Set.Ioo_subset_Icc_self ha))
    (mul_nonneg (by positivity) (exit_mem C i (Set.Ioo_subset_Icc_self ha)).1)
  have h₆ : integral C 1 ≤ 1/2 - 4*e := by unfold integral; rwa [(mean_ends C).2]
  have h₇ := mul_le_of_le_one_right (show 0 ≤ 2/κ by positivity)
    (exit_mem C i ⟨by norm_num,le_rfl⟩).2
  have h₈ : 2/κ ≤ e/2 := (div_le_iff₀ hk).mpr (by linarith)
  change 1-a ≤ (integral C 1 + 2/κ * exit C i 1) - F a at h₃
  dsimp [a] at *
  linarith

theorem small (i : I) (hk : 0 < κ) (hm : Many C (κ * exp κ)) (hv : Moves C)
    (he : 0 < e) (he' : e ≤ 1/8) (hke : 4 ≤ κ * e)
    (hr : (finrank K C : ℝ) / Fintype.card I ≤ 1/2 - 4*e) :
    exit C i (1/2 + 2*e) ≤ exp (-κ * e/2) := by
  let a := (1:ℝ)/2 + 2*e
  let b := (1:ℝ)/2 + 3*e
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  let F := fun x => exp ((a-x)*(κ/2)) * exit C i x
  let D := fun x => exp ((a-x)*(κ/2)) * (-1*(κ/2)) * exit C i x +
    exp ((a-x)*(κ/2)) * rate C i x
  have hd (x) : HasDerivAt F (D x) x :=
    (((hasDerivAt_id' x).const_sub a).mul_const (κ/2)).exp.mul (exit_deriv C i x)
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope F D hab
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hx' : x ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans hx.1,hx.2.trans hb⟩
  have h₁ : exit C i x ≤ 1/2 :=
    (exit_mono C i (Set.Ioo_subset_Icc_self hx') ⟨(ha.trans hab).le,hb.le⟩ hx.2.le).trans
      (bounded i hk hm hv he he' hke hr).le
  have h₂ := (exit_mem C i (Set.Ioo_subset_Icc_self hx')).1
  have h₃ : 0 ≤ D x := by
    have hf := mul_nonneg (mul_nonneg hk.le h₂) (sub_nonneg.mpr h₁)
    have ht : κ/2 * exit C i x ≤ rate C i x := by nlinarith [speed i hk hm hx']
    unfold D
    nlinarith [mul_le_mul_of_nonneg_left ht (exp_pos ((a-x)*(κ/2))).le]
  rw [h,le_div_iff₀ (sub_pos.mpr hab),zero_mul] at h₃
  have ht : F a = exit C i a := by simp [F]
  have h₄ : (a-b)*(κ/2) = -κ*e/2 := by dsimp [a,b]; ring
  rw [ht] at h₃
  change exit C i a ≤ _
  apply (sub_nonneg.mp h₃).trans
  unfold F
  rw [h₄]
  exact mul_le_of_le_one_right (exp_pos _).le
    (exit_mem C i (p:=b) ⟨(ha.trans hab).le,hb.le⟩).2

end Ramsey.Channel
