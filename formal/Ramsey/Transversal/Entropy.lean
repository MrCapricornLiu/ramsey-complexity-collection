module
public import Ramsey.Transversal.Weights
public import Ramsey.Transversal.CountGoal

/-! # Charging increases in entropy to the excess over one -/
@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace Ramsey.Transversal

variable {V : Type} [Fintype V] {n k K : ℕ} {m κ δ ρ U : ℝ}

lemma chord {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    (1+x)*log (1+x) ≤ 2*log 2*x := by
  have h := Real.convexOn_mul_log.2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (sub_nonneg.mpr h1) hx (by ring)
  simp only [smul_eq_mul,show (1-x)*1+x*2 = 1+x by ring,log_one] at h
  linarith

namespace Control

section Numeric

variable (C : Control n k K m κ δ ρ U)
include C

lemma smooth_rise {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (u*(1+x))*smooth n (u*(1+x)) ≤
      (1+x)*(u*smooth n u) + 2/m*(u*x) := by
  have hm := C.m_pos
  have hl := C.log_pos
  have he : log (1+n*(u*(1+x))) ≤ log (1+n*u)+log (1+x) := by
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    nlinarith
  unfold smooth
  calc
    _ ≤ u*(1+x)*((log (1+n*u)+log (1+x))/log n) := by gcongr
    _ = (1+x)*(u*(log (1+n*u)/log n)) + (u/log n)*((1+x)*log (1+x)) := by ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply (mul_le_mul_of_nonneg_left (chord hx hx') (by positivity : 0 ≤ u / log n)).trans
      rw [← C.bits]
      have hl₂ : 0 < log 2 := Real.log_pos (by norm_num)
      apply le_of_eq
      field_simp

lemma smooth_step {u W R : ℝ} {d : Prop} (hu : 0 ≤ u) (hr : 0 ≤ R)
    (hr' : R ≤ 1-flag d) (hw : W = 1-flag d+R) :
    (u*W)*smooth n (u*W) ≤ W*(u*smooth n u) + 2/m*(u*R) := by
  by_cases hd : d
  · simp [flag,hd] at hr' hw
    have he : R = 0 := le_antisymm hr' hr
    simp [hw,he]
  · simp [flag,hd] at hr' hw
    rw [hw]; exact C.smooth_rise hu hr hr'

end Numeric

variable (C : Control (Fintype.card V) k K m κ δ ρ U)
include C

lemma entropy_clip (w : V → ℝ) : entropy κ (clipped U w) ≤ entropy κ w := by
  have h := sum_le_sum (s := univ) (fun x _ => C.clip_single (w x))
  simp only [sum_sub_distrib,← mul_sum] at h
  unfold entropy clipped mass
  linarith

lemma safe_mass {w : V → ℝ} {f s : ℝ} (_hf : κ ≤ f)
    (he : entropy κ w ≤ 1/m+s+3*k*ρ)
    (hs : s ≤ 1-f-κ/4) (hw : within U w) : f ≤ mass w := by
  have hd : 0 ≤ ∑ x, w x * smooth (Fintype.card V) (w x) :=
    sum_nonneg fun x _ => mul_nonneg (hw x).1 (C.smooth_box (hw x)).1
  have hn : 0 ≤ mass w := sum_nonneg fun x _ => (hw x).1
  unfold entropy at he
  nlinarith only [hd,he,C.drift,C.small,hs,C.pos,mul_nonneg C.pos.le hn]

lemma price_aux {w : V → ℝ} (hw : within U w) (hm : κ ≤ mass w) :
    mass w * price (normalize w) ≤
      (entropy κ w - (1-κ/8)*(1-mass w)) * log (Fintype.card V) -
      mass w * log (mass w) := by
  have hp := C.pos.trans_le hm
  have hl := C.log_pos
  have h := C.n_pos
  rw [price,entropy,add_sub_cancel_right]
  rw [mul_sum,sum_mul]
  conv_rhs => rhs; rw [mass,sum_mul]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  by_cases hz : w x = 0
  · simp [normalize,hz]
  have hx : 0 < w x := lt_of_le_of_ne (hw x).1 (Ne.symm hz)
  have hy := log_le_log (mul_pos h hx) (show (Fintype.card V:ℝ)*w x ≤ 1+Fintype.card V*w x by
    linarith)
  unfold normalize smooth
  rw [← mul_div_assoc,log_div (by positivity) hp.ne']
  field_simp
  rw [mul_comm (w x) (Fintype.card V:ℝ)]
  exact sub_le_sub hy le_rfl

lemma safe_price {w : V → ℝ} {f s : ℝ} (hf : κ ≤ f) (hf' : f ≤ 1)
    (he : entropy κ w ≤ 1/m+s+3*k*ρ) (hs : s ≤ 1-f-κ/4)
    (hm : mass w ≤ 1+k*ρ) (hw : within U w) :
    price (normalize w) ≤ (1-f) * log (Fintype.card V) := by
  have hl := C.log_pos
  have hw' := C.safe_mass hf he hs hw
  have hp := C.pos.trans_le (hf.trans hw')
  have ha : entropy κ w - (1-κ/8)*(1-mass w) ≤ mass w*(1-f-κ/64) := by
    have h₁ : 0 ≤ f-κ/8+κ/64 := by linarith [C.pos]
    have h₂ : f-κ/8+κ/64 ≤ 2 := by linarith [C.pos]
    have h₃ : (mass w-1)*(f-κ/8+κ/64) ≤ κ/128*2 :=
      mul_le_mul (by linarith [C.drift]) h₂ h₁ (by linarith [C.pos])
    linarith only [he,hs,C.drift,C.small,h₃,C.pos]
  apply le_of_mul_le_mul_left _ hp
  apply (C.price_aux hw (hf.trans hw')).trans
  have hb : -log (mass w) ≤ κ/64 * log (Fintype.card V) :=
    (neg_le_neg (log_le_log C.pos (hf.trans hw'))).trans C.floor
  linarith only [mul_le_mul_of_nonneg_right ha hl.le,mul_le_mul_of_nonneg_left hb hp.le]

end Control
end Ramsey.Transversal
