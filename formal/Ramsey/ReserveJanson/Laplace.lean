module
public import Ramsey.ReserveJanson.Goal

/-! # A differential inequality for a finite Laplace transform -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {Ω : Type} [Fintype Ω]

def laplace (C : Ω → ℝ) (t : ℝ) : ℝ := 𝔼 g, exp (-t * C g)

def tilted (C : Ω → ℝ) (t : ℝ) : ℝ := 𝔼 g, C g * exp (-t * C g)

theorem laplace_deriv (C : Ω → ℝ) (t : ℝ) :
    HasDerivAt (laplace C) (-tilted C t) t := by
  have hd (g : Ω) : HasDerivAt (fun s : ℝ => exp (-s * C g))
      (-(C g * exp (-t * C g))) t := by
    convert ((hasDerivAt_id' t).neg.mul_const (C g)).exp using 1
    simp only [Pi.neg_apply]
    ring
  have h := (HasDerivAt.fun_sum (u := univ) (A := fun g s => exp (-s * C g))
    (fun g _ => hd g)).div_const (Fintype.card Ω : ℝ)
  unfold laplace tilted
  simp only [Fintype.expect_eq_sum_div_card]
  simpa only [sum_neg_distrib, neg_div] using h

/-- The integrating factor supplies the constant one half in the exponent. -/
theorem laplace_bound [Nonempty Ω] (C : Ω → ℝ) (D : ℝ) (hD : 0 < D)
    (h : ∀ t : ℝ, 0 ≤ t → (1 - t * D) * laplace C t ≤ tilted C t) :
    laplace C (1 / D) ≤ exp (-1 / (2 * D)) := by
  let u (t : ℝ) := t - t ^ 2 * D / 2
  let F (t : ℝ) := exp (u t) * laplace C t
  have du (t : ℝ) : HasDerivAt u (1 - t * D) t := by
    have hi := hasDerivAt_id' t
    convert hi.sub (((hi.pow 2).mul_const D).div_const 2) using 1
    norm_num
    ring
  have hd (t : ℝ) : HasDerivAt F
      (exp (u t) * ((1 - t * D) * laplace C t - tilted C t)) t := by
    convert (du t).exp.mul (laplace_deriv C t) using 1
    ring
  have hm : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (h t (interior_subset ht)))
  have hp : 0 ≤ 1 / D := by positivity
  have hx : F (1 / D) ≤ F 0 := hm Set.self_mem_Ici hp hp
  have h0 : F 0 = 1 := by simp [F, u, laplace]
  have hu : u (1 / D) = 1 / (2 * D) := by unfold u; field_simp; ring
  rw [h0] at hx
  unfold F at hx
  rw [hu] at hx
  rw [neg_div, exp_neg, ← one_div (exp _), le_div_iff₀' (exp_pos _)]
  exact hx

end Ramsey.ReserveJanson
