module
public import Ramsey.GeneralDrop

@[expose] public section

/-! # A common multiplier with finite stability and weighted rank comparison

For factors of degree at most w, the cost of t factors uses stability of
J through 2tw+w. The comparison with I concerns the total weighted mass.
The space I need not be stable or contain J.
-/

noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type} [Fintype σ] {I J A : Space σ} {s t w a D : ℕ} {z θ : ℝ}

/-- At the step adding factor a, the old product and that factor have
combined degree at most aw. The other two contributions are tw and w. -/
theorem Stable.wide_iterate (hJ : Stable J D) (hA : A ≤ V σ w)
    (hd : a*w + t*w + w ≤ D) (hz : 0 ≤ z) (hz' : z^w ≤ 1/4) :
    ∃ P : Func σ, Approx A a P ∧ wideCost J A P w t z ≤
      (1-z^w/2)^a * wideMass J w t z + tail σ (t*w) z := by
  induction a with
  | zero =>
    refine ⟨1,Approx.one,?_⟩
    rw [pow_zero,one_mul]
    have htail : 0 ≤ tail σ (t*w) z := by unfold tail; positivity
    refine le_trans ?_ (le_add_of_nonneg_right htail)
    apply pot_mono (pow_nonneg hz w)
    intro k hk
    have := Nat.mul_le_mul_right w hk
    exact hJ.wide_start hA (by omega)
  | succ a ih =>
    rw [Nat.succ_mul] at hd
    obtain ⟨P,hp,hb⟩ := ih (by omega)
    obtain ⟨q,hq⟩ := hJ.wide_next hA (hp.wide hA) hd hz
    refine ⟨_,Approx.more hp q.property,?_⟩
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-z^w/2)]

variable [DecidableEq σ]

/-- Exponential decay of the weighted cost for a single space A. -/
theorem Stable.wide_small (hJ : Stable J (2*(t*w)+w)) (h1 : 1 ∉ J)
    (hA : A ≤ V σ w) (hw : 1 ≤ w) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card σ : ℝ) ≤ ↑(t*w)) :
    ∃ P : Func σ, Approx A t P ∧ wideCost J A P w t z ≤
      2 * Real.exp (-(z^w*t)/2) * wideMass J w t z := by
  have hzw : z^w ≤ 1/4 :=
    (pow_le_of_le_one hz.le (by linarith) (show w ≠ 0 by omega)).trans hz'
  obtain ⟨P,hp,h⟩ := hJ.wide_iterate (a:=t) (t:=t) hA (by omega) hz.le hzw
  have hm := wide_one h1 hz.le w t
  have hx : (1-z^w/2)^t ≤ Real.exp (-(z^w*t)/2) := by
    rw [show -(z^w * (t:ℝ)) / 2 = t * (-(z^w/2)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(z^w/2))]) _
  have hy : tail σ (t*w) z ≤ Real.exp (-(z^w*t)/2) := by
    apply (layer_tail σ hz hz' ht).trans
    apply Real.exp_le_exp.mpr
    have htw : (t:ℝ) ≤ ↑(t*w) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right t hw)
    nlinarith [show (0:ℝ) ≤ t by positivity]
  refine ⟨P,hp,h.trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ wideMass J w t z by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(z^w*t)/2)).le
  linarith

/-- Products chosen separately for each space have a single multiplier
outside I that sends all their error witnesses into J. -/
theorem general_multiplier (A : Fin s → Space σ)
    (hJ : Stable J (2*(t*w)+w)) (h1 : 1 ∉ J) (hA : ∀ i, A i ≤ V σ w)
    (hw : 1 ≤ w) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card σ : ℝ) ≤ ↑(t*w))
    (hθ : 0 < θ) (hm : θ * wideMass J w t z ≤ wideMass I w t z)
    (hs : 2 * (s:ℝ) < θ * Real.exp (z^w*t/2)) :
    ∃ P : Fin s → Func σ, (∀ i, Approx (A i) t (P i)) ∧
      ∃ f ∈ V σ (t*w), f ∉ I ∧ ∀ i, f ∈ errors J (A i) (P i) := by
  choose P hp hc using fun i => hJ.wide_small h1 (hA i) hw hz hz' ht
  refine ⟨P,hp,?_⟩
  by_contra hn
  have h (k : ℕ) (hk : k ≤ t) : V σ (k*w) ⊓ (⨅ i, errors J (A i) (P i)) ≤ I := by
    intro f hf
    by_contra hfi
    exact hn ⟨f,V_mono _ (Nat.mul_le_mul_right w hk) hf.1,hfi,(Submodule.mem_iInf _).mp hf.2⟩
  have htotal := (hm.trans (wide_joint I J A P hz.le h)).trans
    (Finset.sum_le_sum fun i _ => hc i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
  have hpos : 0 < θ * wideMass J w t z :=
    mul_pos hθ (lt_of_lt_of_le zero_lt_one (wide_one h1 hz.le w t))
  have hratio : 2 * (s:ℝ) * Real.exp (-(z^w*t)/2) / θ < 1 := by
    rw [div_lt_one hθ,neg_div,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    exact hs
  have hlt := mul_lt_mul_of_pos_right hratio hpos
  rw [← mul_assoc,div_mul_cancel₀ _ hθ.ne',one_mul] at hlt
  linarith only [htotal,hlt]

end Ramsey.Parity
