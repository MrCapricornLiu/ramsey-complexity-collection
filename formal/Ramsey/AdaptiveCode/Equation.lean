module
public import Ramsey.AdaptiveCode.Equations
public import Ramsey.AdaptiveCode.Sum
public import Ramsey.AdaptiveCode.FeatureCount

/-! # A common lower bound on equation lines and product indicators -/
@[expose] public section
noncomputable section
open Filter
namespace Ramsey.AdaptiveCode

lemma equation_of_window (win : WindowGoal) : EquationGoal := by
  intro ε hε hε' C a Q ha hQ
  obtain ⟨L,hL,hf⟩ := featureRate_all C (ε/4096) (by positivity)
  obtain ⟨c,hc,hv⟩ := win ε (1/(L:ℝ)) hε hε' (by positivity) (Q*a) Q
    (Nat.mul_pos hQ ha) hQ
  refine ⟨c,hc,?_⟩
  filter_upwards [scaleOK hε hε',hv] with m h h'
  obtain ⟨d,t,z,hD,hwin,ht⟩ := h'
  have hdm : d*(Q*a) ≤ m/L := by
    rw [one_div,inv_mul_eq_div,Nat.floor_div_natCast,Nat.floor_natCast] at hD
    exact hD
  intro V _ _ hn
  refine across_bound h hn ?_
  intro K _ H F ξ _ _ _ hF hξ g
  have hm : ∀ i, Module.finrank F (((features ∘ g) i).V (d*(Q*a))) ≤ 2^scale ε m := by
    intro i
    exact (Submodule.finrank_mono ((features (g i)).mono hdm)).trans (hf m _ hξ)
  have result := @finite_sum V _ (3*m) _ d (Q*a) t Q z K
    (show 1 ≤ scale ε m by have := h.r_ge; omega) H hwin F _ _ hF (features ∘ g) hm
  constructor
  · intro n π
    linarith only [ht,result (π.sum hF)]
  · intro s n π
    linarith only [ht,result (π.sum hF)]

theorem equations : EquationGoal := equation_of_window window

end Ramsey.AdaptiveCode
