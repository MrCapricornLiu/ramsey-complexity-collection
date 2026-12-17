module
public import Ramsey.Scale.Links

/-! # An upper tail for the number of extensions into a specified region -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

variable {V α : Type} [Fintype V] [DecidableEq V] [Fintype α] {t : ℕ} {u : ℝ}

def extenders (w : Fin t → V) (v : α → V) (g : BitsGraph V) :=
  univ.filter (fun a => ¬avoids w (v a) g)

theorem exp_quadratic (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    Real.exp u - 1 ≤ u+2*u^2 := by
  have h := Real.exp_bound_div_one_sub_of_interval hu (show u < 1 by linarith)
  rw [sub_le_iff_le_add]
  apply h.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-u)]
  nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]

theorem single_moment (w : Fin t → V) (hw : Injective w) (x : V)
    (hx : ∀ j, w j ≠ x) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    (𝔼 g, Real.exp (u*flag (¬avoids w x g))) ≤
      Real.exp ((u+2*u^2)*(1/2:ℝ)^t) := by
  have he (g) : Real.exp (u*flag (¬avoids w x g)) =
      1 + (Real.exp u-1)*(1-flag (avoids w x g)) := by
    by_cases h : avoids w x g <;> simp [flag,h]
  simp_rw [he]
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,expect_sub_distrib,
    Fintype.expect_const,avoids_mass w hw x hx,sub_sub_cancel,add_comm]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (exp_quadratic hu hu') (by positivity)) _
    ).trans (Real.add_one_le_exp _)

theorem extension_moment (w : Fin t → V) (hw : Injective w)
    (v : α → V) (hv : Injective v) (hd : ∀ j a, w j ≠ v a) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    (𝔼 g, Real.exp (u*(extenders w v g).card)) ≤
      Real.exp ((u+2*u^2)*(Fintype.card α*(1/2:ℝ)^t)) := by
  let D := fun a => inspects w v (some a)
  let f := fun a g => Real.exp (u*flag (¬avoids w (v a) g))
  have hl (a) (g h : BitsGraph V) (he : ∀ x y, D a x y → g x y = h x y) :
      f a g = f a h := by
    have eq := local_event w v (some a) g h he
    simp only [event] at eq
    have hh : ∀ p, flag (¬p) = 1-flag p := by
      intro p
      by_cases hp : p <;> simp [flag,hp]
    simp only [f,hh,eq]
  have hf (g) : Real.exp (u*(extenders w v g).card) = ∏ a, f a g := by
    simp only [extenders,f,flag,← sum_boole,mul_sum,Real.exp_sum]
    apply prod_congr rfl
    intro a _
    by_cases h : avoids w (v a) g <;> simp [h]
  simp_rw [hf]
  rw [expect_prod_disjoint D f
    (fun a c x y h₁ h₂ => Option.some.inj (at_most_one w v hv hd _ _ x y h₁ h₂)) hl]
  rw [mul_left_comm,Real.exp_nat_mul,← card_univ,← prod_const]
  exact prod_le_prod₀ (fun a _ => expect_nonneg fun g _ => (Real.exp_pos _).le)
    (fun a _ => single_moment w hw _ (fun j => hd j a) hu hu')

theorem extension_tail (w : Fin t → V) (hw : Injective w)
    (v : α → V) (hv : Injective v) (hd : ∀ j a, w j ≠ v a) (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (μ : ℝ) (hμ : (Fintype.card α:ℝ)*(1/2:ℝ)^t = μ) :
    (𝔼 g, flag ((1+3*u)*μ < (extenders w v g).card)) ≤ Real.exp (-(u^2*μ)) := by
  have h := extension_moment w hw v hv hd hu hu'
  rw [hμ] at h
  calc
    _ ≤ Real.exp ((u+2*u^2)*μ) / Real.exp (u*((1+3*u)*μ)) := by
      rw [le_div_iff₀ (Real.exp_pos _), expect_mul]
      refine le_trans (expect_le_expect fun g _ => ?_) h
      by_cases hb : (1+3*u)*μ < (extenders w v g).card
      · rw [flag,ite_eq_left hb,one_mul,Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left hb.le hu
      · rw [flag,ite_eq_right hb,zero_mul]
        exact (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

end Ramsey.Scale
