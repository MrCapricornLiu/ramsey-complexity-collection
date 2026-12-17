module
public import Ramsey.CoreDrawScale.Decompose
public import Ramsey.CoreDrawScale.Rates

/-! # Vanishing deficit at any fixed positive rate of the matrix error -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreDrawScale

open CoreFlow CoreLocal Filter Topology

theorem deficit_limit {L M θ c : ℝ} {ε : ℕ → ℝ} (hc : 0 < c)
    (h₁ : tilt θ*M - θ*L < 0) (h₂ : 12 * tilt θ - Real.log 2 * c < 0)
    (he : ∀ᶠ m : ℕ in atTop, 0 ≤ ε m ∧ ε m ≤ (2:ℝ)^(-c*(m:ℝ))) :
    Tendsto (fun m : ℕ => deficit (3*m) θ (tol m) (ε m) (L*m) (M*m)) atTop (𝓝 0) := by
  have ha := exponential_decay 7 h₁
  have hb : Tendsto (fun m : ℕ => (m:ℝ)^8 * ε m) atTop (𝓝 0) := by
    have hneg : 0 - Real.log 2 * c < 0 :=
      sub_neg.mpr (mul_pos (Real.log_pos (by norm_num)) hc)
    simpa only [zero_mul, Real.exp_zero, mul_one] using bounded_decay 8 hneg he
  have hd := bounded_decay 8 h₂ he
  have hf := bounded_decay 9 h₂ he
  have h := (swell_limit θ).mul ((((ha.const_mul 9).add (hb.const_mul 27)).add
    (hd.const_mul (27*Real.exp θ))).add (hf.const_mul (324*tilt θ*Real.exp θ)))
  simp only [mul_zero, add_zero] at h
  exact h.congr' (Eventually.of_forall fun m => (deficit_decompose m L M θ (ε m)).symm)

theorem result : Goal := by
  intro L M c hM hL hc
  obtain ⟨θ,ht,h₁,h₂⟩ := rates hM hL hc
  exact ⟨θ,ht.le,fun _ he => deficit_limit hc h₁ h₂ he⟩

end Ramsey.CoreDrawScale
