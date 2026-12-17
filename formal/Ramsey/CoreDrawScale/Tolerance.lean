module
public import Ramsey.CoreDrawScale.Goal

/-! # Accumulated normalization over linearly and quadratically many factors -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreDrawScale

open CoreFlow CoreLocal Filter Topology

theorem tol_pos {m : ℕ} (hm : 0 < m) : 0 < tol m := by unfold tol; positivity

theorem tol_nonneg (m : ℕ) : 0 ≤ tol m := by unfold tol; positivity

private theorem inv_power (k : ℕ) (hk : k ≠ 0) (a : ℝ) :
    Tendsto (fun m : ℕ => a / (m:ℝ)^k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop)

theorem tol_limit : Tendsto tol atTop (𝓝 0) := inv_power 5 (by decide) 1

theorem tol_eventually : ∀ᶠ m : ℕ in atTop, 0 < tol m ∧ tol m ≤ 1/2 := by
  filter_upwards [eventually_gt_atTop 0, tol_limit.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num))] with m hm ht
  exact ⟨tol_pos hm, le_of_lt ht⟩

private theorem factor_power (n : ℕ → ℕ)
    (hn : Tendsto (fun m => (n m:ℝ) * tol m) atTop (𝓝 0)) :
    Tendsto (fun m => factor (tol m) ^ n m) atTop (𝓝 1) := by
  have hu := (hn.mul_const 2).rexp
  rw [zero_mul, Real.exp_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro m
    exact one_le_pow₀ (by unfold factor; linarith only [tol_nonneg m])
  · intro m
    dsimp
    rw [mul_assoc, Real.exp_nat_mul]
    apply pow_le_pow_left₀
    · unfold factor
      have := tol_nonneg m
      positivity
    · unfold factor
      linarith only [Real.add_one_le_exp (tol m * 2)]

theorem tol_sq : Tendsto (fun m : ℕ => ((3*m:ℕ):ℝ)^2 * tol m) atTop (𝓝 0) := by
  refine (inv_power 3 (by decide) 9).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold tol
  push_cast
  field_simp
  ring

theorem factor_sq :
    Tendsto (fun m : ℕ => factor (tol m) ^ ((3*m)^2)) atTop (𝓝 1) := by
  apply factor_power
  simp only [Nat.cast_pow]
  exact tol_sq

theorem growth_limit :
    Tendsto (fun m : ℕ => growth (3*m) (factor (tol m))) atTop (𝓝 1) := by
  unfold growth
  apply factor_power
  refine (inv_power 4 (by decide) 12).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold tol
  push_cast
  field_simp
  ring

theorem factor_limit :
    Tendsto (fun m : ℕ => factor (tol m) ^ (3*m)) atTop (𝓝 1) := by
  apply factor_power
  refine (inv_power 4 (by decide) 3).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold tol
  push_cast
  field_simp

theorem tolerance : ToleranceGoal :=
  ⟨tol_eventually, factor_sq, growth_limit, factor_limit⟩

end Ramsey.CoreDrawScale
