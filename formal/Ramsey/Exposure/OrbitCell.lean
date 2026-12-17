module
public import Ramsey.Exposure.Shear

/-! # The orbit lower bound for resampling one cell -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {h j c : ℕ} {U V : Plane h} {f : Cell h 0 → ℝ}

theorem many_points {I : Type} [Fintype I] (A : Plane h) (g : I → ℝ) (x : ℝ)
    (e : A → I) (hi : Injective e) (hc : h ≤ finrank K A + c)
    (hg : ∀ i, 0 ≤ g i) (hx : 0 ≤ x) (he : ∀ a, x ≤ g (e a)) :
    (2:ℝ)^h*x ≤ 2^c * ∑ i, g i := by
  have h₁ : (2:ℝ)^(finrank K A) * x = ∑ _a : A, x := by
    rw [sum_const,card_univ,plane_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ (2:ℝ)^(finrank K A + c)*x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) hx
    _ = 2^c * (∑ _a : A, x) := by rw [← h₁,pow_add]; ring
    _ ≤ 2^c * (∑ i ∈ univ.image e, g i) := by
      rw [sum_image hi.injOn]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => he a) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg hg) (by positivity)

def Stable (U V : Plane h) (f : Cell h 0 → ℝ) : Prop :=
  ∀ a : Twin h, a.fixes U V → ∀ p, f (a.move p) = f p

def byRow (f : Cell h 0 → ℝ) (u : Addr h) := ∑ p, mark (p.u = u) * f p

theorem byRow_nn (hf : ∀ p, 0 ≤ f p) (u : Addr h) : 0 ≤ byRow f u :=
  sum_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (hf _)

theorem byRow_sum (f : Cell h 0 → ℝ) : ∑ u, byRow f u = ∑ p, f p := by
  unfold byRow
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_eq_single p.u]
  · rw [mark_of rfl,one_mul]
  intro v hv
  rw [mark_not (Ne.symm hv),zero_mul]

def fee (j : ℕ) (U : Plane h) (x : Addr h) : ℕ := j+2+h*stall U x

theorem column_orbit (hu : finrank K U ≤ j) (hs : Stable U V f) (hf : ∀ p, 0 ≤ f p)
    (p : Cell h 0) : (2:ℝ)^h*f p ≤ 2^(fee j V p.w) * byRow f p.u := by
  obtain ⟨A,a,ha,h⟩ := directions V U p.w p.u
  let e (d : A) := (a d).transpose.move p
  have hw (d : A) : (e d).w = p.w + d.val := (h d).2.1
  have hi : Injective e := by
    intro d d' he
    have he' := congrArg Cell.w he
    rw [hw,hw] at he'
    exact Subtype.ext (add_left_cancel he')
  apply many_points A (fun q => mark (q.u = p.u) * f q) _ e hi
    (by unfold fee; omega) (fun q => mul_nonneg (mark_nonneg _) (hf _)) (hf p)
  intro d
  have h₁ : (e d).u = p.u := (h d).2.2
  have h₂ : f (e d) = f p := hs (a d).transpose ⟨(h d).1.2,(h d).1.1⟩ p
  rw [h₁,h₂,mark_of rfl,one_mul]

theorem cell_orbit (hu : finrank K U ≤ j) (hv : finrank K V ≤ j)
    (hs : Stable U V f) (hf : ∀ p, 0 ≤ f p) (p : Cell h 0) :
    f p ≤ (2:ℝ)^(fee j U p.u + fee j V p.w) * (𝔼 q, f q) := by
  obtain ⟨A,a,ha,hp⟩ := directions U V p.u p.w
  have hm := many_points (c:=fee j U p.u) A
    (fun v => (2:ℝ)^(fee j V p.w) * byRow f v) ((2:ℝ)^h*f p)
    (fun d => p.u + d.val) (fun _ _ e => Subtype.ext (add_left_cancel e))
    (by unfold fee; omega) (fun _ => mul_nonneg (by positivity) (byRow_nn hf _))
    (mul_nonneg (by positivity) (hf p)) (fun d => by
      have ht := column_orbit hu hs hf ((a d).move p)
      rw [hs _ (hp d).1,Twin.move_u,Twin.move_w,(hp d).2.1,(hp d).2.2] at ht
      exact ht)
  rw [← mul_sum,byRow_sum,← mul_assoc ((2:ℝ)^(fee j U p.u)),← pow_add] at hm
  have ne : Nonempty (Cell h 0) := ⟨p⟩
  have hc : (Fintype.card (Cell h 0):ℝ) ≤ (2:ℝ)^h * 2^h := by
    have hx := cell_card h 0
    rw [pow_zero,mul_one] at hx
    nlinarith [show (0:ℝ) ≤ 2^h by positivity]
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hc (hf p)).trans (by rw [mul_assoc]; exact hm)

end Ramsey.Exposure
