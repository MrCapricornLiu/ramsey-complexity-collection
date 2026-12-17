module
public import Ramsey.CoreDrawScale.Tolerance

/-! # Separating the four polynomial-exponential terms in the deficit -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreDrawScale

open CoreFlow CoreLocal Filter Topology

theorem swell_limit (θ : ℝ) :
    Tendsto (fun m : ℕ => (swell (3*m) θ (tol m))^(3*m)) atTop (𝓝 1) := by
  have h := (tol_sq.mul_const (8*tilt θ)).rexp
  rw [zero_mul,Real.exp_zero] at h
  have hf := factor_limit.mul h
  rw [mul_one] at hf
  refine hf.congr' (Eventually.of_forall fun m => ?_)
  dsimp only [swell]
  rw [mul_pow, ← Real.exp_nat_mul]
  unfold factor
  congr 2
  ring

theorem deficit_decompose (m : ℕ) (L M θ e : ℝ) :
    deficit (3*m) θ (tol m) e (L*m) (M*m) =
      (swell (3*m) θ (tol m))^(3*m) *
        (9*((m:ℝ)^7 * Real.exp ((tilt θ*M-θ*L)*m)) +
         27*((m:ℝ)^8 * e) +
         (27*Real.exp θ)*((m:ℝ)^8 * Real.exp (12*tilt θ*m) * e) +
         (324*tilt θ*Real.exp θ)*((m:ℝ)^9 * Real.exp (12*tilt θ*m) * e)) := by
  unfold deficit drift
  rw [Real.exp_add θ]
  have h₁ : tilt θ * (M * m) - θ * (L * m) = (tilt θ*M-θ*L)*m := by ring
  have h₂ : 4*((3*m:ℕ):ℝ)*tilt θ = 12*tilt θ*m := by push_cast; ring
  rw [h₁,h₂]
  unfold tol
  simp only [one_div, div_inv_eq_mul]
  push_cast
  ring

end Ramsey.CoreDrawScale
