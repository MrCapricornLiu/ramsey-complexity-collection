module
public import Ramsey.AdaptiveCode.SumGoal
public import Ramsey.AdaptiveCode.Stable
public import Ramsey.AdaptiveCode.Weighted
public import Ramsey.AdaptiveCode.Tensor
public import Ramsey.AdaptiveCode.View

/-! # Lower bounds for semantic sums on a restricted grid -/
@[expose] public section
noncomputable section
open Finset Module Filter
namespace Ramsey.AdaptiveCode

theorem finite_sum : FiniteSumGoal := by
  intro V _ k r d w t Q z K hr hv hw F _ _ hF A hd s n π
  obtain ⟨P,G,U,hl,_,ha,hg⟩ := hv F (fun i => (A i).V (d*w)) hd
  let B := sliced A P
  have hU : ∀ i, (B i).V (d*w) ≤ U := by
    rintro i _ ⟨f,hf,rfl⟩
    exact ha i f hf
  let I := idealSpace U G (16*r+2)
  have hq : ∀ S : Finset (Fin k), S.card ≤ 16*r+2+1 → Regular U G S :=
    fun S hs => hg S (by omega)
  have hdis : Disjoint I (boxSpace U ∅) :=
    box_disjoint (fun S hs => hq S (by omega))
  have hsteps : 2*(Fintype.card F*(Fintype.card F*t)) ≤ 16*r*d := by
    refine le_trans ?_ hw.steps
    gcongr
  refine weighted (levels B w) I hw.pos hw.small ?_ ?_ ?_ ?_ (π.slice hl)
  · simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hw.tail
  · apply tensor_bound B U I d w t z hU hdis hw.pos.le
    simpa only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hw.thin
  · apply grid_stable hU hq
    rw [← Nat.mul_assoc (16*r+2) d w]
    exact Nat.mul_le_mul_right w (hsteps.trans (Nat.mul_le_mul_right d (Nat.le_add_right _ _)))
  · intro S hS f hf hx
    have h' : Fintype.card F*t ≤ Fintype.card F*(Fintype.card F*t) :=
      Nat.le_mul_of_pos_left _ Fintype.card_pos
    have h'' : (Fintype.card F*t)*w ≤ 16*r*(d*w) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    exact input_grid hU h'' hS hf hx

lemma sum_of_window (win : WindowGoal) : SumGoal := by
  intro ε δ hε hε' hδ w Q hw hQ
  obtain ⟨c,hc,hv⟩ := win ε δ hε hε' hδ w Q hw hQ
  refine ⟨c,hc,?_⟩
  filter_upwards [scaleOK hε hε',hv] with m h h'
  obtain ⟨d,t,z,hD,hwin,ht⟩ := h'
  intro V _ _ hn
  refine across_bound h hn ?_
  intro K _ H F _ _ hF A ha s n π
  have hm : ∀ i, finrank F ((A i).V (d*w)) ≤ 2^scale ε m := by
    intro i
    apply (Submodule.finrank_mono ((A i).mono hD)).trans
    exact_mod_cast (ha i).trans (h.ranks hn)
  have hb := finite_sum (show 1 ≤ scale ε m by have := h.r_ge; omega)
    H hwin F hF A hm π
  linarith

end Ramsey.AdaptiveCode
