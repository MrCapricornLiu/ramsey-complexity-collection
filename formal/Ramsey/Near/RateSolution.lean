module
public import Ramsey.Near.Rate
public import Ramsey.Near.TradeSolution

/-! # Limiting cost as soon as the additive excess dominates √m -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Ramsey.Near.Tradeoff

variable {m t : ℕ}

open BinaryRamsey Filter Topology

theorem log_bound (hm : 256 ≤ m) : (Window.bits m + 2)^2 ≤ m := by
  have h (n : ℕ) (hn : 8 ≤ n) : (n+2)^2 ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith
  exact (h _ (show 8 ≤ Nat.log 2 m from Nat.le_log_of_pow_le (by decide) hm)).trans
    (Nat.pow_log_le_self _ (by omega))

theorem decreasing {h : ℕ} (ht : h ≤ t) : risk m t ≤ risk m h := by
  apply expect_le_expect
  intro G _
  apply flag_mono
  intro hb hh
  apply hb
  intro v
  obtain ⟨hu,u,hmin,hcost,ha⟩ := hh v
  exact ⟨hu,u,hmin,hcost,fun g hg a hp hl => ha g hg a hp (ht.trans hl)⟩

theorem rate_solution : RateGoal := by
  intro t ht hu
  have h₁ : ∀ᶠ m in atTop, 1 ≤ t m ∧ Window.bits m + 2 ≤ t m ∧ t m < m := by
    filter_upwards [hu,eventually_ge_atTop 256, ht.eventually (eventually_ge_atTop 1)]
      with m hm hp he
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h : √(m:ℝ) ≤ t m := by
      simpa using (le_div_iff₀ (sqrt_pos_of_pos hm')).mp he
    have hf : ((Window.bits m + 2:ℕ):ℝ) ≤ √(m:ℝ) :=
      le_sqrt_of_sq_le (by exact_mod_cast log_bound hp)
    have : Window.bits m + 2 ≤ t m := by exact_mod_cast (hf.trans h)
    omega
  have h₂ : Tendsto (fun m => eta m (t m)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => by unfold eta; positivity) (fun m => ?_) ht.inv_tendsto_atTop
    change √(m:ℝ) / t m * exp (-((t m:ℝ)^2) / m) ≤ ((t m:ℝ) / √(m:ℝ))⁻¹
    rw [inv_div]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
  have h₃ : Tendsto (fun m : ℕ => 1/((2:ℝ)^m)^2) atTop (𝓝 0) := by
    simpa [div_pow] using hv.pow 2
  refine ⟨h₁,by simpa [error] using (h₂.add h₃).const_mul (2^39:ℝ),?_⟩
  have hb : Tendsto (fun m : ℕ => 4*(1/2:ℝ)^m) atTop (𝓝 0) := by
    simpa using hv.const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun m => ?_) ?_ hb
  · unfold risk
    apply expect_nonneg
    intro G _
    unfold flag
    split <;> norm_num
  filter_upwards [h₁,solution.2] with m hm he using (decreasing hm.2.1).trans he

end Ramsey.Near.Tradeoff
