module
public import Ramsey.Transversal.Average
public import Ramsey.Transversal.Entropy
public import Ramsey.Transversal.ReserveGoal

/-! # Quantitative bounds for one patch of a relation -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

variable {V I : Type} [Fintype V] [Fintype I] {n k K : ℕ} {m κ δ ρ U : ℝ}

def pair (D : V → V → Prop) (w v : V → ℝ) :=
  av w (fun x => av v (fun y => flag (D x y)))

def updateRaw (w : V → ℝ) (W : V → V → ℝ) (x y : V) := w y * W x y

def stepCost (m : ℝ) (w : V → ℝ) (R : V → V → ℝ) (x : V) :=
  2/m * av w (R x)

def drift (w : V → ℝ) (W : V → V → ℝ) (h : V → ℝ) (x : V) :=
  av (updateRaw w W x) h - av w h

/-- The right-hand marginal is the current measure, without normalization. -/
structure Patch (δ : ℝ) (p w : V → ℝ) (D : V → V → Prop) (W R : V → V → ℝ) : Prop where
  wpos : ∀ y, 0 ≤ w y
  size : mass w ≤ 2
  lo : ∀ x y, 0 ≤ R x y
  hi : ∀ x y, R x y ≤ 1 - flag (D x y)
  eqn : ∀ x y, W x y = 1 - flag (D x y) + R x y
  cut : ∀ L : ℝ, 0 ≤ L → ∀ h, Mass.Box h L →
    av p (fun x => |drift w W h x|) ≤ 2*L*δ

variable {p w v : V → ℝ} {D : V → V → Prop} {W R : V → V → ℝ}

lemma Fill.patch (h : Fill D p (normalize w) δ)
    (hp : ∀ x, 0 ≤ w x) (hm : 0 < mass w) (hm' : mass w ≤ 2) (hδ : 0 ≤ δ) :
    Patch δ p w D h.W h.R := by
  refine ⟨hp,hm',h.lo,h.hi,h.eqn,?_⟩
  intro L hL u hu
  have he (x : V) : drift w h.W u x =
      av w (fun y => u y * (h.W x y - 1)) := by
    unfold drift av updateRaw
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he,av_scale hm,abs_mul,abs_of_pos hm]
  rw [av_mul]
  apply (mul_le_mul_of_nonneg_left (h.cut _ hL u hu) hm.le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hm' (by positivity)

lemma flag_box (q : Prop) : 0 ≤ flag q ∧ flag q ≤ 1 := by
  unfold flag; split <;> norm_num

namespace Patch
variable (H : Patch δ p w D W R)
include H

lemma ranges (x y : V) : 0 ≤ W x y ∧ W x y ≤ 2 ∧ R x y ≤ 1 := by
  rw [H.eqn]
  constructor
  · linarith [(flag_box (D x y)).2,H.lo x y]
  · constructor <;> linarith [(flag_box (D x y)).1,H.hi x y]

lemma active {x y : V} (ha : 0 < updateRaw w W x y) : 0 < w y ∧ ¬D x y := by
  unfold updateRaw at ha
  refine ⟨pos_of_mul_pos_left ha (H.ranges x y).1,?_⟩
  intro hd
  have hu := H.hi x y
  have hw := H.eqn x y
  simp [flag,hd] at hu hw
  exact ha.not_ge (mul_nonpos_of_nonneg_of_nonpos (H.wpos y) (hw.trans_le hu))

lemma raw_pos (x y : V) : 0 ≤ updateRaw w W x y :=
  mul_nonneg (H.wpos y) (H.ranges x y).1

lemma cost_range (hm : 0 < m) (x : V) :
    0 ≤ stepCost m w R x ∧ stepCost m w R x ≤ 4/m := by
  have hn : 0 ≤ av w (R x) := sum_nonneg fun y _ => mul_nonneg (H.wpos y) (H.lo x y)
  have hle : av w (R x) ≤ mass w := sum_le_sum fun y _ =>
    mul_le_of_le_one_right (H.wpos y) (H.ranges x y).2.2
  unfold stepCost
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left (hle.trans H.size)
    (by positivity : 0 ≤ 2/m)).trans (by apply le_of_eq; ring)⟩

lemma drift_cost (hp : Dist K p) : av p (fun x => av w (R x)) ≤ pair D p w + 2*δ := by
  have he (x : V) : av w (R x) =
      av w (fun y => flag (D x y)) + drift w W (fun _ => 1) x := by
    unfold drift av updateRaw
    rw [← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rw [H.eqn]; ring
  simp_rw [he]
  rw [av_add]
  unfold pair
  apply add_le_add le_rfl
  refine (av_mono hp (fun _ => le_abs_self _)).trans ?_
  simpa only [mul_one] using H.cut 1 (by norm_num) (fun _ => 1) (by intro; simp)

lemma entropy_step (C : Control (Fintype.card V) k K m κ δ ρ U) (x : V)
    (hm : |drift w W (fun _ => 1) x| ≤ ρ)
    (he : |drift w W (fun y => smooth (Fintype.card V) (w y)) x| ≤ ρ) :
    entropy κ (clipped U (updateRaw w W x)) ≤ entropy κ w + stepCost m w R x + 3*ρ := by
  apply (C.entropy_clip _).trans
  have h := sum_le_sum (s := univ) (fun y _ =>
    C.smooth_step (H.wpos y) (H.lo x y) (H.hi x y) (H.eqn x y))
  have hh : (∑ y, W x y * (w y * smooth (Fintype.card V) (w y))) =
      av (updateRaw w W x) (fun y => smooth (Fintype.card V) (w y)) :=
    sum_congr rfl fun y _ => by simp only [updateRaw]; ring
  rw [sum_add_distrib,hh,← mul_sum] at h
  simp only [drift,av,mul_one] at hm he h
  unfold entropy mass stepCost av
  change (∑ y, updateRaw w W x y * smooth (Fintype.card V) (updateRaw w W x y)) ≤ _ at h
  have hx := mul_le_mul_of_nonneg_left (abs_le.mp hm).1
    (show 0 ≤ 1-κ/8 by linarith [C.le])
  linarith only [h,hx,(abs_le.mp he).2,C.tol,mul_pos C.tol C.pos]

end Patch
end Ramsey.Transversal
