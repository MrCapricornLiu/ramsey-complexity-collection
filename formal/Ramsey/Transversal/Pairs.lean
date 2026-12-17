module
public import Ramsey.Transversal.Patch

/-! # Joint drift without any independence between updated lists -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

variable {V : Type} [Fintype V] {k K : ℕ} {m κ δ ρ U : ℝ}
variable {p w v : V → ℝ} {D E : V → V → Prop} {W R A B : V → V → ℝ}

lemma av_bound {w f : V → ℝ} {c : ℝ} (hp : ∀ x, 0 ≤ w x) (h : ∀ x, f x ≤ c) :
    av w f ≤ mass w * c := by
  rw [mass,sum_mul]
  exact av_mono' hp h

lemma pair_clip {w v : V → ℝ} (hu : 0 ≤ U) (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (F : V → V → Prop) : pair F (clipped U w) (clipped U v) ≤ pair F w v := by
  apply sum_le_sum
  intro x _
  have h (y : V) := (flag_box (F x y)).1
  refine mul_le_mul (min_le_right _ _) (sum_le_sum ?_) (sum_nonneg ?_) (hw x)
  · exact fun y _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (h y)
  · exact fun y _ => mul_nonneg (le_min hu (hv y)) (h y)

namespace Patch

variable (H : Patch δ p w D W R) (J : Patch δ p v E A B)
include H

lemma one_end (hp : Dist K p) (F : V → V → Prop) (hv : ∀ z, 0 ≤ v z) (hv' : mass v ≤ 2)
    {a : V → V → ℝ} {L : ℝ} (ha : ∀ x z, 0 ≤ a x z) (hb : ∀ x z, a x z ≤ L)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) :
    av p (fun x => |pair F (updateRaw w W x) (updateRaw v a x) -
      pair F w (updateRaw v a x)|) ≤ 4*L*δ := by
  have h (x : V) : |pair F (updateRaw w W x) (updateRaw v a x) -
      pair F w (updateRaw v a x)| ≤
      L * av v (fun z => |drift w W (fun y => flag (F y z)) x|) := by
    unfold pair
    rw [av_flip (updateRaw w W x),av_flip w,← av_sub]
    apply (av_abs (fun z => mul_nonneg (hv z) (ha x z))).trans
    rw [← av_mul]
    unfold av updateRaw
    apply sum_le_sum
    intro z _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hb x z) (abs_nonneg _)) (hv z)
  apply (av_mono hp h).trans
  rw [av_mul,av_flip]
  have h₁ := av_bound hv (fun z => H.cut 1 (by norm_num) (fun y => flag (F y z))
    (fun y => flag_box _))
  have h₂ := mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ 2*1*δ)
  exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) hL).trans (by ring_nf; exact le_rfl)

include J in
lemma pair_drift (hp : Dist K p) (F : V → V → Prop) (hδ : 0 ≤ δ) :
    av p (fun x => |pair F (updateRaw w W x) (updateRaw v A x) -
      pair F w v|) ≤ 12*δ := by
  have h₁ := H.one_end hp F J.wpos J.size (fun x z => (J.ranges x z).1)
    (fun x z => (J.ranges x z).2.1) (by norm_num) hδ
  have h₂ := J.one_end hp (fun y z => F z y) H.wpos H.size
    (a := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) zero_le_one hδ
  have he (x : V) : updateRaw w (fun _ _ => 1) x = w := by
    ext; simp [updateRaw]
  have hf (u : V → ℝ) : pair (fun y z => F z y) u w = pair F w u :=
    av_flip _ _ _
  simp_rw [he,hf] at h₂
  apply (av_mono hp (fun x => abs_sub_le _ (pair F w (updateRaw v A x)) _)).trans
  rw [av_add]
  linarith only [h₁,h₂]

omit H in
lemma charge_bound (H' : Patch δ (normalize v) w D W R)
    (hp : Dist K (normalize v)) {a f : ℝ}
    (C : Control (Fintype.card V) k K m κ δ ρ U)
    (ha : 0 ≤ a) (hf : κ ≤ f) (hv : f ≤ mass v)
    (hd : pair D v w ≤ a+k*ρ) :
    av (normalize v) (stepCost m w R) ≤ 2/m*a/f + surcharge k m κ δ ρ := by
  have hk := C.pos
  have hm := C.m_pos
  have hr := C.tol
  have hδ := C.prec
  have hx := hk.trans_le hf
  have hy := hx.trans_le hv
  have hz := hf.trans hv
  unfold pair at hd
  rw [av_scale hy] at hd
  have he : pair D (normalize v) w ≤ a/f + (k*ρ)/κ := by
    refine (le_div_iff₀' hy |>.mpr hd).trans ?_
    rw [add_div]
    gcongr
  have ht : 2*δ ≤ 4*δ/κ := by
    rw [le_div_iff₀ hk]
    nlinarith only [mul_le_mul_of_nonneg_left C.le hδ.le,hδ]
  unfold stepCost surcharge
  rw [av_mul]
  apply (mul_le_mul_of_nonneg_left
    ((H'.drift_cost hp).trans (add_le_add he ht)) (by positivity : 0 ≤ 2/m)).trans
  exact le_of_eq (by ring)

end Patch
end Ramsey.Transversal
