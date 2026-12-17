module
public import Ramsey.CoreFlow.Perturb

/-! # Forecasting the next exponential moment -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix
open Real (exp)

variable {I V : Type}
  {W B : Table I V} {k A η D θ τ L M H : ℝ} {x z : I → V} {p b : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I} {π : I → ℕ} {i j l : I}

variable [Fintype V]

theorem exp_shift {a c t : ℝ} (ha : a ≤ t) :
    exp a ≤ exp c + exp t * |a-c| := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c-a)) (Real.exp_pos a).le
  rw [← Real.exp_add, show a + (c-a) = c by ring] at h
  have d := mul_le_mul_of_nonneg_left (le_abs_self (a-c)) (Real.exp_pos a).le
  linarith only [h,d,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (abs_nonneg (a-c))]

theorem moment_sum (hW : Integral W B) (p : I → V → ℝ) (i j : I) (v : V) (θ : ℝ) :
    (∑ y, p i y * (W j i v y * exp (θ * B i j y v))) ≤
    exp (tilt θ * ∑ y, p i y * mark W B i j y v) +
      |(∑ y, p i y * W i j y v)-1| := by
  simp only [hW.moment,mul_add,sum_add_distrib,mul_left_comm (p i _) (tilt θ),
    ← mul_sum]
  linarith only [Real.add_one_le_exp (tilt θ * ∑ y, p i y * mark W B i j y v),
    le_abs_self ((∑ y, p i y * W i j y v)-1)]

variable [Fintype I]
local notation "n" => Fintype.card I

theorem factor_moment (hW : Integral W B) (hp : ∀ j ∈ S, Dist (p j) k)
    (hf : First S π i) (hj : j ∈ S.erase i) (v : V) (hθ : 0 ≤ θ) (hb : b j v ≤ L) :
    let t := θ * (b j v - L) +
      tilt θ * forecast W B p (before π (S.erase i) j) j v
    exp t * (∑ y, p i y * (W j i v y * exp (θ * B i j y v))) ≤
      exp (expo W B p b π S θ L j v) +
      exp (θ+4*(n:ℝ)*tilt θ) * |(∑ y, p i y * W i j y v)-1| := by
  intro t
  have ha := tilt_nonneg hθ
  have he : t ≤ θ + 4*(n:ℝ)*tilt θ := by
    let U := before π (S.erase i) j
    have h1 := predicted_le hW (U:=U)
      (fun l hl => hp l (mem_of_mem_erase (before_spec _ _ _ hl))) j v
    have h2 : (U.card:ℝ) ≤ n := by exact_mod_cast card_le_univ U
    have h3 : forecast W B p U j v ≤ 4 * (n:ℝ) := by linarith
    unfold t
    linarith only [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left hb hθ,hθ]
  apply le_trans (mul_le_mul_of_nonneg_left (moment_sum hW p i j v θ) (Real.exp_pos t).le)
  rw [mul_add,← Real.exp_add]
  apply add_le_add
  · apply le_of_eq; congr 1
    rw [expo,forecast_first hf hj]
    unfold t
    ring
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (abs_nonneg _)

end Ramsey.CoreFlow
