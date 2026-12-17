module
public import Ramsey.Slice.Count

/-! # Independent witnesses lie on a row and a column -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Slice.Design

variable {I J X B A : Type} {l : ℕ} [Fintype B] [DecidableEq B] [Fintype J]
    {D : Design I J X B A l} {S : Finset (Block I J X B)}

theorem independent (h : Hom D.link S false) :
    S.card < 2 + l + 2*(Fintype.card J + Fintype.card B) := by
  let R := S.toLeft
  let T := S.toRight.toLeft
  let W := S.toRight.toRight
  have htot : R.card + (T.card + W.card) = S.card :=
    congrArg (R.card + ·) card_toLeft_add_card_toRight |>.trans card_toLeft_add_card_toRight
  have hr : Set.InjOn Prod.snd (R : Set (I × Bool)) := by
    intro u hu v hv he
    by_contra hn
    exact h.left.negative hu hv hn (fun h' => hn (Prod.ext h' he))
  have hr' := singles hr
  rw [Fintype.card_bool] at hr'
  have ht : T.card < l := D.graph.small _ _ h.right.left
  rcases W.eq_empty_or_nonempty with e | ⟨w,hw⟩
  · rw [e,card_empty] at htot
    omega
  let p (z : Witness B J) := z.1 = w.1
  have ha : (W.filter p).card ≤ Fintype.card (J × Bool) := by
    refine singles (f:=Prod.snd) ?_
    intro u hu v hv he
    exact Prod.ext (Eq.trans (mem_filter.mp hu).2 (Eq.symm (mem_filter.mp hv).2)) he
  have hb : (W.filter fun z => ¬p z).card ≤ Fintype.card (B × Bool) := by
    have fixed (z) (hz : z ∈ W.filter fun v => ¬p v) : z.2.1 = w.2.1 := by
      obtain ⟨hzm,hne⟩ := mem_filter.mp hz
      by_contra hn
      exact h.right.right.negative hzm hw (fun e => hne (congrArg Prod.fst e)) ⟨hne,hn⟩
    refine singles (f:=fun z => (z.1,z.2.2)) ?_
    intro u hu v hv he
    exact Prod.ext (Prod.mk.inj he).1
      (Prod.ext ((fixed u hu).trans (fixed v hv).symm) (Prod.mk.inj he).2)
  simp only [Fintype.card_prod,Fintype.card_bool] at ha hb
  have := W.card_filter_add_card_filter_not p
  omega

end Ramsey.Slice.Design
