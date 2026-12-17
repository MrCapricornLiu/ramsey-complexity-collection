module
public import Ramsey.CliqueScale.Goal

/-! # An elementary choice of one size parameter for the three lifts -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueScale

open Real

structure Large (k x : ℕ) : Prop where
  enough : 4000 ≤ x
  large : 0 < k
  logs : 1 ≤ log k
  upper : (x:ℝ)^27 * (log k)^3 ≤ k
  approx : scale k / 2 ≤ x

lemma eventual : ∀ᶠ k : ℕ in atTop, ∃ x, Large k x := by
  let u : ℝ := 4000
  have hu : 1 ≤ u := by unfold u; norm_num
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (24*u^27))
  filter_upwards [ht,eventually_ge_atTop 1] with k h hk
  change 24*u^27 ≤ log k at h
  have hl : 1 ≤ log k := by linarith [one_le_pow₀ hu (n:=27)]
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hL : 0 < log k := by linarith
  have hc : scale k ^ 27 = (k:ℝ)/(log k)^3 := by
    unfold scale
    simpa using Real.rpow_inv_natCast_pow (n:=27) (show 0 ≤ (k:ℝ)/(log k)^3 by positivity)
      (by decide)
  have hle : u ≤ scale k := by
    have hexp := Real.pow_div_factorial_le_exp (log k) hL.le 4
    rw [Real.exp_log hp] at hexp
    norm_num [Nat.factorial] at hexp
    apply le_of_pow_le_pow_left₀ (n:=27) (by decide) (by unfold scale; positivity)
    rw [hc,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h (pow_nonneg hL.le 3)]
  let x := ⌊scale k⌋₊
  have hx : 4000 ≤ x := Nat.le_floor (by simpa [u] using hle : (4000:ℕ) ≤ scale k)
  refine ⟨x,hx,hk,hl,?_,?_⟩
  · have hf : (x:ℝ) ≤ scale k := Nat.floor_le (by linarith)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg x) hf 27)
      (by positivity : 0 ≤ (log k)^3)).trans ((le_div_iff₀ (by positivity)).mp hc.le)
  · have ht' : scale k < (x:ℝ)+1 := Nat.lt_floor_add_one _
    have h1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    linarith

variable {k x H M s : ℕ}

namespace Large
variable (v : Large k x) (hh : 4000 ≤ H) (hm : 2 ≤ M)
    (hc : (H:ℝ) * (M:ℝ)^2 ≤ 4*(x:ℝ)^27)
include v hh hm hc

theorem prices : H ≤ k ∧ M ≤ k ∧
    (H:ℝ)*(M:ℝ)^2 * (log k)^3 ≤ 4*k := by
  have hpr : (H:ℝ)*(M:ℝ)^2 * (log k)^3 ≤ 4*k := by
    have h := v.logs
    apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (log k)^3)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left v.upper (by norm_num)
  have hl : (H:ℝ)*(M:ℝ)^2 ≤ 4*k :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ v.logs)).trans hpr
  have hm2 : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hh4 : (4:ℝ) ≤ H := by exact_mod_cast (show 4 ≤ H by omega)
  refine ⟨?_,?_,hpr⟩
  · have ht : (4:ℝ) ≤ (M:ℝ)^2 := by nlinarith
    exact_mod_cast (show (H:ℝ) ≤ k by nlinarith)
  · have ht : (M:ℝ) ≤ (M:ℝ)^2 := by nlinarith
    exact_mod_cast (show (M:ℝ) ≤ k by nlinarith)

theorem width (hs : (s:ℝ) ≤ 1000*(M:ℝ)^2*(log M)^2) :
    s ≤ k ∧ (s:ℝ)*H*log k ≤ 4000*k := by
  obtain ⟨_,hmk,ht⟩ := v.prices hh hm hc
  have hl := v.logs
  have hlog : log M ≤ log k :=
    Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast hmk)
  have hlim : (s:ℝ)*H*log k ≤ 4000*k := by
    calc
      _ ≤ 1000*(M:ℝ)^2*(log k)^2*H*log k := by
        have h0 := Real.log_natCast_nonneg M
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hs.trans (by gcongr)
      _ = 1000*((H:ℝ)*(M:ℝ)^2 * (log k)^3) := by ring
      _ ≤ _ := by linarith
  have hh' : (4000:ℝ) ≤ (H:ℝ) := by exact_mod_cast hh
  have ht' : (s:ℝ)*4000 ≤ 4000*k :=
    (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg s)).trans
      ((le_mul_of_one_le_right (by positivity) hl).trans hlim)
  exact ⟨by exact_mod_cast (show (s:ℝ) ≤ k by linarith),hlim⟩

end Large

end Ramsey.CliqueScale
