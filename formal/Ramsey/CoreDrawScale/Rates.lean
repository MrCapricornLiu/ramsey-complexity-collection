module
public import Ramsey.CoreDrawScale.Goal

/-! # Two negative exponential rates from a single positive tilt -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreDrawScale

open CoreFlow CoreLocal Filter Topology

theorem rates {L M c : ℝ} (hM : 0 ≤ M) (hL : M < L) (hc : 0 < c) :
    ∃ θ : ℝ, 0 < θ ∧ tilt θ*M - θ*L < 0 ∧ 12 * tilt θ - Real.log 2 * c < 0 := by
  have hl := lt_of_le_of_lt hM hL
  have hg : 0 < L-M := sub_pos.mpr hL
  have hb := Real.log_pos (show (1:ℝ)<2 by norm_num)
  let θ := min (1/2) (min ((L-M)/(2*L)) (Real.log 2*c/48))
  have ht : 0 < θ := by unfold θ; positivity
  have ht₀ : θ ≤ 1/2 := min_le_left _ _
  have ht₁ : θ ≤ (L-M)/(2*L) := (min_le_right _ _).trans (min_le_left _ _)
  have ht₂ : θ ≤ Real.log 2*c/48 := (min_le_right _ _).trans (min_le_right _ _)
  have hd : 0 < 1-θ := by linarith only [ht₀]
  have hx : tilt θ ≤ θ/(1-θ) := by
    unfold tilt
    have h := Real.exp_bound_div_one_sub_of_interval ht.le (by linarith only [ht₀])
    refine le_trans (sub_le_sub h (le_refl 1)) ?_
    field_simp
    linarith
  refine ⟨θ,ht,?_,?_⟩
  · have hml : M < L*(1-θ) := by
      linarith only [hL,(le_div_iff₀ (by positivity : 0 < 2*L)).mp ht₁]
    apply sub_neg.mpr
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx hM)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd, mul_assoc]
    exact mul_lt_mul_of_pos_left hml ht
  · have hxt : tilt θ ≤ 2*θ := by
      refine hx.trans ((div_le_iff₀ hd).mpr ?_)
      linarith only [mul_le_mul_of_nonneg_left ht₀ ht.le]
    linarith only [hxt,ht₂,mul_pos hb hc]

theorem exponential_decay (k : ℕ) {a : ℝ} (ha : a < 0) :
    Tendsto (fun m : ℕ => (m:ℝ)^k * Real.exp (a*m)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one k (Real.exp_pos a).le
    (Real.exp_lt_one_iff.mpr ha)
  exact h.congr' (Eventually.of_forall fun m => by simp only [mul_comm a (m:ℝ), Real.exp_nat_mul])

theorem bounded_decay (k : ℕ) {ε : ℕ → ℝ} {a c : ℝ}
    (ha : a - Real.log 2 * c < 0)
    (he : ∀ᶠ m : ℕ in atTop, 0 ≤ ε m ∧ ε m ≤ (2:ℝ)^(-c*(m:ℝ))) :
    Tendsto (fun m : ℕ => (m:ℝ)^k * Real.exp (a*m) * ε m) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exponential_decay k ha)
  · filter_upwards [he] with m hm
    exact mul_nonneg (by positivity) hm.1
  · filter_upwards [he] with m hm
    refine le_trans (mul_le_mul_of_nonneg_left hm.2 (by positivity)) ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc, ← Real.exp_add]
    exact le_of_eq (by ring_nf)

end Ramsey.CoreDrawScale
