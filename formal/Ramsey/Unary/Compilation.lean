module
public import Ramsey.Unary.CompilationGoal

/-! # Flatten derivation trees without introducing any new multiplication charges -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

open MvPolynomial

namespace Compile

variable {ι V F : Type} [Fintype V] [LinearOrder ι] [LinearOrder V] [Field F]
  {R : V → V → Prop} {q : ℕ} {C : Finset (Finset V)} {n m : ℕ}

def Paid (R : V → V → Prop) (q : ℕ) (C : Finset (Finset V))
    (p : MvPolynomial (ι × V) F) : Prop :=
  ∀ e ∈ p.support, valid R (fun _ _ => True) e → (vset e).card = q → vset e ∈ C

def Legal (R : V → V → Prop) (q : ℕ) (C : Finset (Finset V))
    (l : Fin n → MvPolynomial (ι × V) F) (i : Fin n) : Prop :=
  ∃ u : SequenceStep R false l i, ∀ j ∈ u.sources, Paid R q C (l j)

lemma embed {l : Fin n → MvPolynomial (ι × V) F} {l' : Fin m → MvPolynomial (ι × V) F}
    (h : ∀ i, Legal R q C l i) (f : Fin n → Fin m) (hs : StrictMono f)
    (hl : ∀ i, l' (f i) = l i) (t : Fin n) : Legal R q C l' (f t) := by
  obtain ⟨u,hu⟩ := h t
  cases u with
  | input hi => exact ⟨.input (by rwa [hl]),by simp [SequenceStep.sources]⟩
  | order ho => cases ho
  | clause i he => exact ⟨.clause i (by rwa [hl]),by simp [SequenceStep.sources]⟩
  | linear j k hj hk a b he => exact ⟨.linear (f j) (f k) (hs hj) (hs hk) a b
      (by rwa [hl,hl,hl]),by simp [SequenceStep.sources]⟩
  | times j hj z he =>
    refine ⟨.times (f j) (hs hj) z (by rwa [hl,hl]),?_⟩
    simpa [SequenceStep.sources, hl] using (show Paid R q C (l j) from
      hu j (mem_singleton_self _))

lemma join {l : Fin n → MvPolynomial (ι × V) F}
    {r : Fin m → MvPolynomial (ι × V) F} (h : ∀ i, Legal R q C l i)
    (g : ∀ i, Legal R q C r i) : ∀ i, Legal R q C (Fin.append l r) i := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · exact embed h (Fin.castAdd m) (fun _ _ hi => hi) (Fin.append_left l r)
  · exact embed g (Fin.natAdd n) (fun _ _ hi => (Fin.natAdd_lt_natAdd_iff n).mpr hi)
      (Fin.append_right l r)

lemma extend {l : Fin n → MvPolynomial (ι × V) F} {p}
    (h : ∀ i, Legal R q C l i)
    (ht : Legal R q C (Fin.snoc l p) (Fin.last n)) : ∀ i, Legal R q C (Fin.snoc l p) i := by
  intro t
  refine Fin.lastCases ht ?_ t
  exact embed h Fin.castSucc (fun _ _ hi => Fin.castSucc_lt_castSucc_iff.mpr hi)
    (Fin.snoc_castSucc _ _)

lemma realize {p : MvPolynomial (ι × V) F}
    (h : Proves R (fun _ _ => True) q C p) :
    ∃ m, ∃ l : Fin m → MvPolynomial (ι × V) F, (∀ i, Legal R q C l i) ∧ ∃ t, l t = p := by
  induction h with
  | @input p h =>
    exact ⟨1,fun _ => p,fun _ => ⟨.input h,by simp [SequenceStep.sources]⟩,0,rfl⟩
  | @linear p g a b _ _ hp hg =>
    obtain ⟨u,l,hl,i,hi⟩ := hp
    obtain ⟨v,r,hr,j,hj⟩ := hg
    refine ⟨u+v+1,Fin.snoc (Fin.append l r) (a • p + b • g),
      extend (join hl hr) ?_,Fin.last _,Fin.snoc_last _ _⟩
    exact ⟨.linear (i.castAdd v).castSucc (j.natAdd u).castSucc (Fin.castSucc_lt_last _)
      (Fin.castSucc_lt_last _) a b (by simp only [Fin.snoc_last,Fin.snoc_castSucc,
        Fin.append_left,Fin.append_right,hi,hj]),by simp [SequenceStep.sources]⟩
  | @times p z _ pay hp =>
    obtain ⟨u,l,hl,i,hi⟩ := hp
    refine ⟨u+1,Fin.snoc l (X z * p),extend hl ?_,Fin.last _,Fin.snoc_last _ _⟩
    refine ⟨.times i.castSucc (Fin.castSucc_lt_last i) z
      (by simp only [Fin.snoc_last,Fin.snoc_castSucc,hi,mul_comm]),?_⟩
    simpa [SequenceStep.sources, Fin.snoc_castSucc, hi] using (show Paid R q C p from pay)

end Compile

theorem compile_proof : CompilationGoal := by
  intro ι V F _ _ _ _ R q C h
  obtain ⟨n,l,hr,ht⟩ := Compile.realize h
  let rules := fun t => Classical.choose (hr t)
  let seq : Sequence ι F R false n := ⟨l,rules,ht⟩
  refine ⟨n,seq,?_⟩
  intro W hW
  obtain ⟨i,hi,e,he,hv,_,hq,rfl⟩ := (seq.mem_charged W).mp hW
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  exact Classical.choose_spec (hr j) i hj e he hv hq

theorem compile_vertex : VertexTransferGoal := by
  intro V F _ _ _ R k q C hi h
  exact compile_proof (Fin k) V F R q C (count_to_positions hi h)

end Ramsey.Unary
