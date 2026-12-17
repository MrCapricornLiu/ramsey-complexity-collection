module
public import Ramsey.Slice.Count

/-! # A clique omits a different row or column for each witness

If different labels occur on its columns, distance alone pays for
all columns and the witnesses use only the column budget.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Slice.Design

variable {I J X B A : Type} {l : ℕ} [Fintype B] [DecidableEq B]
    {D : Design I J X B A l} {S : Finset (Block I J X B)}

theorem clique [Fintype I] [Fintype J] (h : Hom D.link S true) :
    S.card ≤ Fintype.card I + Fintype.card J := by
  let R := S.toLeft
  let T := S.toRight.toLeft
  let W := S.toRight.toRight
  have htot : R.card + (T.card + W.card) = S.card :=
    congrArg (R.card + ·) card_toLeft_add_card_toRight |>.trans card_toLeft_add_card_toRight
  have hr : Set.InjOn Prod.fst (R : Set (I × Bool)) := by
    intro u hu v hv he
    by_contra hn
    exact h.left.positive hu hv hn he
  have hw : Set.InjOn (fun w : Witness B J => w.2.1) ↑W := by
    intro u hu v hv he
    by_contra hn
    exact (h.right.right.positive hu hv hn).2 he
  have hrc (r : I × Bool) (hr' : r ∈ R) (v : J × X) (hv : v ∈ T) : r.2 = D.C v.2 r.1 :=
    h.cross hr' (mem_toLeft.mp hv)
  by_cases mix : ∃ u ∈ T, ∃ v ∈ T, u.2 ≠ v.2
  · obtain ⟨u,hu,v,hv,hne⟩ := mix
    let Q := diff (D.C u.2 ∘ D.ι) (D.C v.2 ∘ D.ι)
    have hq : l < Q.card := D.far _ _ hne
    have ht : T.card < l := D.graph.small _ _ h.right.left
    have hb : R.card + Q.card ≤ Fintype.card I := by
      apply doubles hr (D.ι.injective.injOn (s:=↑Q))
      intro r hr' b hb he
      apply (mem_filter.mp hb).2
      simp only [comp_apply,← he,← hrc r hr' _ hu,← hrc r hr' _ hv]
    have := singles hw
    omega
  push Not at mix
  have ht : Set.InjOn Prod.fst (T : Set (J × X)) :=
    fun u hu v hv he => Prod.ext he (mix u hu v hv)
  let p (w : Witness B J) := ∀ r ∈ R, r.1 ≠ D.ι w.1
  have hi : R.card + (W.filter p).card ≤ Fintype.card I := by
    refine doubles hr (g:=fun w => D.ι w.1) ?_ ?_
    · intro u hu v hv he
      by_contra hn
      exact (h.right.right.positive (mem_filter.mp hu).1 (mem_filter.mp hv).1 hn).1
        (D.ι.injective he)
    exact fun r hr' w hw' => (mem_filter.mp hw').2 r hr'
  have hj : T.card + (W.filter fun w => ¬p w).card ≤ Fintype.card J := by
    refine doubles ht (hw.mono (filter_subset _ W)) ?_
    intro v hv w hw' he
    obtain ⟨hwm,hn⟩ := mem_filter.mp hw'
    unfold p at hn
    push Not at hn
    obtain ⟨r,hr',er⟩ := hn
    have ha : D.matchBit r w := h.cross hr' (mem_toRight.mp hwm)
    have hb : D.mismatch v w := h.right.cross hv hwm
    have hc := hrc r hr' v hv
    rw [er] at hc
    exact hb he (hc.symm.trans (ha er))
  have := W.card_filter_add_card_filter_not p
  omega

end Ramsey.Slice.Design
