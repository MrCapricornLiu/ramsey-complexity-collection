module
public import Ramsey.Transversal.Weights

/-! # Finite weighted sums, cut tests, and an exponential estimate -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

variable {X V I : Type} [Fintype X] [Fintype V] {K : ℕ} {p : X → ℝ}

/-- This notation is also used with weights that do not sum to one. -/
def av (p : X → ℝ) (f : X → ℝ) := ∑ x, p x * f x

lemma av_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : av p f = av p g :=
  congrArg _ (funext h)

lemma av_const (hp : Dist K p) (c : ℝ) : av p (fun _ => c) = c := by
  rw [av,← sum_mul,hp.1,one_mul]

lemma av_mono (hp : Dist K p) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av p f ≤ av p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp.2 x).1

lemma av_mono' {p f g : X → ℝ} (hp : ∀ x, 0 ≤ p x) (h : ∀ x, f x ≤ g x) :
    av p f ≤ av p g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)

lemma av_add (p f g : X → ℝ) :
    av p (fun x => f x + g x) = av p f + av p g := by simp [av,mul_add,sum_add_distrib]

lemma av_sub (p f g : X → ℝ) :
    av p (fun x => f x - g x) = av p f - av p g := by simp [av,mul_sub,sum_sub_distrib]

lemma av_mul (p : X → ℝ) (c : ℝ) (f : X → ℝ) :
    av p (fun x => c * f x) = c * av p f := by
  rw [av,av,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma av_sum (p : X → ℝ) (S : Finset I) (f : X → I → ℝ) :
    av p (fun x => ∑ i ∈ S, f x i) = ∑ i ∈ S, av p (fun x => f x i) := by
  simp only [av,mul_sum]; rw [sum_comm]

lemma av_flip (p : X → ℝ) (q : V → ℝ) (f : X → V → ℝ) :
    av p (fun x => av q (f x)) = av q (fun y => av p (fun x => f x y)) := by
  simp only [av,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma av_abs {w f : X → ℝ} (hw : ∀ x, 0 ≤ w x) : |av w f| ≤ av w (fun x => |f x|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (hw x)]

lemma av_scale {w : X → ℝ} (hm : 0 < mass w) (f : X → ℝ) :
    av w f = mass w * av (normalize w) f := by
  rw [av,av,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold normalize
  field_simp

lemma av_bad (hp : Dist K p) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    {C ρ : ℝ} (hρ : 0 < ρ) (h : av p f ≤ C) :
    av p (fun x => flag (ρ < f x)) ≤ C/ρ := by
  apply (le_div_iff₀ hρ).mpr
  rw [mul_comm,← av_mul]
  apply (av_mono hp _).trans h
  intro x
  unfold flag
  split
  · linarith
  · simpa using hf x

lemma av_exp (hp : Dist K p) {Y : X → ℝ} {m κ D : ℝ} (hm : 0 < m)
    (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hy : ∀ x, 0 ≤ Y x ∧ Y x ≤ 4/m) (hd : av p Y ≤ D) :
    av p (fun x => exp (κ*m/128 * Y x)) ≤ exp (κ*m/128 * ((1+κ/16)*D)) := by
  let t := κ*m/128
  have ht : 0 < t := by unfold t; positivity
  have hx (x : X) : exp (t*Y x) ≤ 1 + (t*(1+κ/16)) * Y x := by
    have hu : t*Y x ≤ κ/32 := calc
      _ ≤ t*(4/m) := mul_le_mul_of_nonneg_left (hy x).2 ht.le
      _ = κ/32 := by unfold t; field_simp; ring
    have hz : 0 ≤ t*Y x := mul_nonneg ht.le (hy x).1
    apply (exp_bound_div_one_sub_of_interval hz (by linarith)).trans
    rw [div_le_iff₀ (by linarith : 0 < 1-t*Y x)]
    have hb : t*Y x*(1+κ/16) ≤ κ/16 :=
      (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1+κ/16)).trans (by nlinarith)
    nlinarith only [mul_le_mul_of_nonneg_left hb hz]
  apply (av_mono hp hx).trans
  rw [av_add,av_const hp,av_mul]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [add_comm,← mul_assoc]
  gcongr

end Ramsey.Transversal
