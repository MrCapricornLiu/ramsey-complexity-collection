module
public import Ramsey.UniformMatrix.Scale

/-! # Integral compensation in one event of polynomially high probability -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

open Real Filter

private theorem parameters (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ) ∧ 200 ≤ (n:ℝ)^(a/4) ∧
      2 * (exp 1)^2 ≤ (n:ℝ)^(a/8) ∧
      (n:ℝ) * exp (-(((n:ℝ)^(a/8))^2)/2) ≤ 1 := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h4 := tendsto_rpow_atTop (show 0 < a/4 by positivity)
  have h8 := tendsto_rpow_atTop (show 0 < a/8 by positivity)
  have hlog := (isLittleO_log_rpow_atTop (show 0 < a/4 by positivity)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hn.eventually_ge_atTop 1, (h4.comp hn).eventually_ge_atTop 200,
    (h8.comp hn).eventually_ge_atTop (2*(exp 1)^2), hn.eventually hlog] with n h1 h2 h3 h4'
  refine ⟨h1, h2, h3, ?_⟩
  have hp : 0 < (n:ℝ) := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg h1),
    abs_of_pos (by positivity : 0 < (n:ℝ)^(a/4))] at h4'
  have eq : ((n:ℝ)^(a/8))^2 = (n:ℝ)^(a/4) := by
    rw [← rpow_mul_natCast hp.le]
    congr 1
    norm_num
    ring
  rw [eq, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul,
    ← log_le_iff_le_exp hp]
  linarith only [h4']

private theorem failure_mono {P Q : Prop} (h : P → Q) : flag (¬Q) ≤ flag (¬P) := by
  unfold flag
  split_ifs <;> norm_num
  tauto

theorem allResult : AllGoal := by
  intro a ha
  filter_upwards [parameters a ha] with n hn
  intro V _ hV
  obtain ⟨h1, h2, h3, h4⟩ := hn
  let t := (n:ℝ)^(a/8)
  have ht : 1 ≤ t := one_le_rpow h1 (by positivity)
  have ht' : 0 < t := by linarith
  have hac : (Fintype.card V : ℝ) * exp (-(t^2)/2) ≤ 1 := by rw [hV]; exact h4
  calc
    _ ≤ 𝔼 g : BitsGraph V, flag (¬ ∀ c, Balanced g c (8*t^2 + 2*t)) := by
      apply expect_le_expect
      intro g _
      exact failure_mono fun h c => all_of_balanced h1 ha h2 (h c)
    _ ≤ 8*t/(8*t^2) := finite_bound V t (8*t^2) ht h3 hac (by positivity)
    _ = _ := by
      rw [neg_div, rpow_neg (Nat.cast_nonneg n)]
      change 8*t/(8*t^2) = t⁻¹
      field_simp

theorem result : Goal := by
  intro a ha _
  filter_upwards [allResult a ha] with n hn
  intro V _ hV
  refine le_trans ?_ (hn V hV)
  apply expect_le_expect
  intro g _
  exact failure_mono fun h c => at_base (h c)

end Ramsey.UniformMatrix
