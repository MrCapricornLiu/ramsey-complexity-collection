module
public import Ramsey.Critical.Solution
public import Ramsey.Palette.Ball

/-! # Repeating one vertex on a variable set of rows

For a homogeneous set R, take a point v in it. A Boolean vector z marks
the positions carrying v. If fewer than |R| positions are unmarked we can
fill those positions injectively from R without v. For this completion
only quadratic collisions at v can falsify inputs.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}
open BinaryRamsey
open Parity (coord coord_V mul_V one_V)

variable {m : ℕ} {g : RG m} {R : Finset (Vert m)} {c : Bool} {v : Vert m}

def Pattern (R : Finset (Vert m)) (v : Vert m) (z : Point (Positions m))
    (x : Positions m → Vert m) : Prop :=
  (∀ i, x i ∈ R) ∧ (∀ i, x i = v ↔ z i = true) ∧
  ∀ i j, i ≠ j → x i = x j → x i = v

theorem realize (hv : v ∈ R) (z : Point (Positions m))
    (hz : hammingDist (fun _ => true) z < R.card) :
    ∃ x, Pattern R v z x := by
  let U := univ.filter fun i => true ≠ z i
  have hu (i) : i ∈ U ↔ z i ≠ true := by simp only [U,mem_filter,mem_univ,true_and]; exact ne_comm
  have hc : Fintype.card U ≤ Fintype.card (R.erase v) := by
    rw [Fintype.card_coe,Fintype.card_coe,card_erase_of_mem hv]
    change U.card < R.card at hz
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let x (i) := if h : i ∈ U then (e ⟨i,h⟩).val else v
  refine ⟨x,?_,?_,?_⟩
  · intro i
    unfold x
    split
    next h => exact mem_of_mem_erase (e ⟨i,h⟩).property
    exact hv
  · intro i
    unfold x
    split
    next h => exact iff_of_false (ne_of_mem_erase (e ⟨i,h⟩).property) ((hu i).mp h)
    next h => exact iff_of_true rfl (not_ne_iff.mp (mt (hu i).mpr h))
  intro i j hn he
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · simp only [x,dite_eq_left hi,dite_eq_left hj] at he
      exact False.elim (hn (congrArg Subtype.val (e.injective (Subtype.ext he))))
    rwa [show x j = v by simp [x,hj]] at he
  simp [x,hi]

def OnlyPairs (R : Finset (Vert m)) (v : Vert m) (c : Bool)
    (f : Func (Variable m)) : Prop :=
  ∃ p ∈ V (Positions m) 2, p (fun _ => false) = 0 ∧
    ∀ z x, Pattern R v z x → f (chooseBranch c x) = p z

theorem pair_input (h : HSet g R c) (v : Vert m) (t : ClauseIndex m) :
    OnlyPairs R v c (failure (Core.signed g t)) := by
  let i := t.1.val.1
  let j := t.1.val.2
  let a := t.2.1
  let b := t.2.2
  have he : i ≠ j := t.1.property.ne
  have hif (x : Positions m → Vert m) :
      failure (Core.signed g t) (chooseBranch c x) =
        if x i = a ∧ x j = b ∧ (a=b ∨ edge g a b ≠ c) then 1 else 0 := by
    rw [failure,Core.signed_eq,booleanEval_ramseyInput]
    rfl
  by_cases e : a=v ∧ b=v
  · have he' := mul_V (coord_V i) (coord_V j)
    norm_num at he'
    refine ⟨coord i * coord j,he',by simp [coord],?_⟩
    intro z x hx
    simp only [hif,e.1,e.2,hx.2.1]
    cases hi : z i <;> cases hj : z j <;> simp [coord,hi,hj]
  refine ⟨0,Submodule.zero_mem _,rfl,?_⟩
  intro z x hx
  rw [hif]
  refine ite_eq_right fun hh => e ?_
  have ha := hh.1
  have hb := hh.2.1
  have hab : x i = x j := by
    by_contra hn
    exact hh.2.2.elim (fun ee => hn (ha.trans (ee.trans hb.symm)))
      (fun bad => bad (by rw [← ha,← hb]; exact h _ (hx.1 i) _ (hx.1 j) hn))
  have hv := hx.2.2 i j he hab
  exact ⟨ha.symm.trans hv,hb.symm.trans (hab.symm.trans hv)⟩

theorem on_pattern (h : HSet g R c) (v : Vert m) (f : Func (Variable m))
    (hf : f ∈ span K (Core.inputs (Core.signed g))) : OnlyPairs R v c f := by
  refine Submodule.span_induction (p:=fun f _ => OnlyPairs R v c f) ?_
    ⟨0,Submodule.zero_mem _,rfl,fun _ _ _ => rfl⟩ ?_ ?_ hf
  · rintro _ ⟨t,rfl⟩
    exact pair_input h v t
  · rintro f g _ _ ⟨p,hp,ep,h⟩ ⟨q,hq,eq,h'⟩
    exact ⟨p+q,Submodule.add_mem _ hp hq,by simp [ep,eq],
      fun z x hx => by simp [h z x hx,h' z x hx]⟩
  rintro a f _ ⟨p,hp,ep,h⟩
  exact ⟨a • p,Submodule.smul_mem _ _ hp,by simp [ep],
    fun z x hx => by simp [h z x hx]⟩

end Ramsey.Critical
