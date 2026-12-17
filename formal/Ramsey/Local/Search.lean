module
public import Ramsey.Local.Screen
public import Ramsey.Local.Batch

@[expose] public section

/-! # A search with at most one reachable leaf per original clause

First handle all diagonal pairs, then query the selector. Each off-diagonal
ordered pair belongs to exactly one of the two branches. A label charged
to a local test is no longer charged to any later test on that pair.
-/

noncomputable section
open scoped Classical
open Finset MvPolynomial BinaryRamsey
namespace Ramsey.Local

variable {m d : ℕ} {g : RG m}

namespace Search

def view (i : Pairs m) : Pair m → Variable m :=
  Sum.elim (fun b => some (i.val.1,b)) (fun b => some (i.val.2,b))

def readPair (i : Pairs m) (x : Assignment m) : Point m := x ∘ view i

def diag (m : ℕ) : Finset (Point m) := univ.filter fun z => left z = right z

def off (g : RG m) (c : Bool) : Finset (Point m) :=
  univ.filter fun z => left z ≠ right z ∧ edge g (left z) (right z) ≠ c

private theorem budget (g : RG m) :
    (off g false).card + (off g true).card + (diag m).card = Fintype.card (Point m) := by
  have h : off g false ∪ off g true = univ.filter fun z : Point m => ¬ left z = right z := by
    ext z
    cases e : edge g (left z) (right z) <;> simp [off,e]
  have h' : Disjoint (off g false) (off g true) := by
    rw [disjoint_left]
    intro z
    cases e : edge g (left z) (right z) <;> simp [off,e]
  rw [← card_union_of_disjoint h',h,Nat.add_comm]
  exact (card_filter_add_card_filter_not (fun z : Point m => left z = right z)).trans card_univ

theorem separates (hd : 1 ≤ d) (i : Pairs m) :
    Tree.Separates (readPair i) d := by
  intro z w h
  have hn : ∃ b, z b ≠ w b := Function.ne_iff.mp h
  obtain ⟨b,hb⟩ := hn
  refine ⟨fun t => t b = z b,rfl,Ne.symm hb,?_⟩
  let P : Query (Variable m) := if z b then X (view i b) else 1-X (view i b)
  refine ⟨P,?_,fun x => ?_⟩
  · unfold P
    split
    · simpa using hd
    · exact (totalDegree_sub _ _).trans (by simpa using hd)
  · cases e : x (view i b) <;> cases h : z b <;>
      simp [P,booleanEval,h,e,readPair]

private theorem lifts (i : Pairs m) {P : Query (Pair m)} (h : P.totalDegree ≤ d) :
    Tree.Queryable d (fun x => booleanEval P (readPair i x) ≠ 0) := by
  refine ⟨rename (view i) P,(totalDegree_rename_le _ _).trans h,fun x => ?_⟩
  simp [booleanEval,eval_rename,readPair,Function.comp_def]
  rfl

private theorem equality (hd : m ≤ d) (i : Pairs m) :
    Tree.Queryable d (fun x => readPair i x ∈ diag m) := by
  let Q (b : Fin m) : Query (Pair m) := 1-(X (.inl b)-X (.inr b))
  let P := ∏ b, Q b
  have hq (b : Fin m) : (Q b).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_sub _ _).trans (by simp)
  have hp : P.totalDegree ≤ d :=
    (totalDegree_finsetProd _ _).trans ((sum_le_sum (g:=fun _ => 1)
      fun b _ => hq b).trans (by simpa using hd))
  have he (z : Point m) : booleanEval P z ≠ 0 ↔ z ∈ diag m := by
    unfold P
    rw [booleanEval,map_prod,Finset.prod_ne_zero_iff]
    simp only [diag,mem_filter,mem_univ,true_implies,true_and,funext_iff]
    refine forall_congr' fun b => ?_
    cases e : z (.inl b) <;> cases f : z (.inr b) <;>
      simp [Q,left,right,e,f]
  simp_rw [← he]
  exact lifts i hp

abbrev axioms (g : RG m) := ramseyInputs (Positions m) (ZMod 2) g

private theorem blame {S : Set (Assignment m)} {B : Finset (Point m)}
    (i : Pairs m) (h : ∀ z ∈ B, ∀ x ∈ S, Bad g (x none) z) :
    Tree.Blame (axioms g) (readPair i) S B := by
  intro z hz
  refine ⟨ramseyInput g i.val.1 i.val.2 (left z) (right z),
    ⟨_,_,i.property.ne,_,_,rfl⟩,fun x hx he => ?_⟩
  rw [booleanEval_ramseyInput,ite_eq_left]
  exact ⟨congrArg left he,congrArg right he,h _ hz _ hx⟩

private theorem color (hp : Pieces g d) (hd : 1 ≤ d) (hu : Unsat (simple g))
    (c : Bool) (S : Set (Assignment m)) (hs : ∀ x ∈ S, x none = c)
    (hne : ∀ i, ∀ x ∈ S, readPair i x ∉ diag m) :
    Tree (axioms g) d S (Fintype.card (Pairs m) * (off g c).card) := by
  rw [← Nat.zero_add (Fintype.card (Pairs m) * _),← Finset.card_univ]
  apply Tree.scan _ readPair (separates hd)
  · intro i
    apply blame
    intro z hz x hx
    exact .inr (by rw [hs _ hx]; exact (mem_filter.mp hz).2.2)
  · intro i z hz
    obtain ⟨P,hP,he,h⟩ := hp c z (.inr (mem_filter.mp hz).2.2)
    refine ⟨fun z => booleanEval P z ≠ 0,by simp [he],lifts i hP,fun x hx h' => ?_⟩
    have e := h (readPair i x) ((show ∀ y : ZMod 2, y ≠ 0 → y = 1 by decide) _ h')
    have hn : left (readPair i x) ≠ right (readPair i x) := by
      simpa [diag] using hne i x hx
    exact mem_filter.mpr ⟨mem_univ _,hn,e.resolve_left hn⟩
  · intro T ht hw
    apply Tree.empty
    rintro ⟨x,hx⟩
    have hv : ∃ C, IsInput (simple g) C ∧ ¬Sat x C := by
      by_contra! h'
      exact hu ⟨x,h'⟩
    obtain ⟨_,⟨i,j,hij,u,v,rfl⟩,hc⟩ := hv
    obtain ⟨rfl,rfl,hc⟩ := (sat_clause g x i j u v).mp hc
    let b : Pairs m := ⟨(i,j),hij⟩
    have hn : left (readPair b x) ≠ right (readPair b x) := by
      simpa [diag] using hne b x (ht hx)
    apply hw b (mem_univ _) x hx
    rw [hs _ (ht hx)] at hc
    exact mem_filter.mpr ⟨mem_univ _,hn,hc.resolve_left hn⟩

end Search

open Search in
theorem Pieces.tree (h : Pieces g d) (hd : m ≤ d) (hd' : 1 ≤ d) (hu : Unsat (simple g)) :
    Tree (ramseyInputs (Positions m) (ZMod 2) g) d Set.univ
      (Fintype.card (ClauseIndex m)) := by
  have hc : Fintype.card (ClauseIndex m) = Fintype.card (Pairs m) * Fintype.card (Point m) := by
    simp [ClauseIndex,Pairs,Vertex,Point,Pair,pow_add]
  rw [hc,← budget g,Nat.mul_add,Nat.mul_add,← Finset.card_univ]
  apply Tree.scan _ readPair (separates hd')
  · intro i
    exact blame i fun z hz _ _ => .inl (mem_filter.mp hz).2
  · intro i z hz
    exact ⟨fun w => w ∈ diag m,hz,equality hd i,fun _ _ he => he⟩
  · intro T _ ht
    apply Tree.split_on (fun x => x none = true)
    · refine ⟨X none,by simpa using hd',fun x => ?_⟩
      cases e : x none <;> simp [booleanEval,e]
    · apply color h hd' hu false
      · exact fun _ hx => Bool.eq_false_iff.mpr hx.2
      · exact fun i x hx => ht i (mem_univ _) x hx.1
    · apply color h hd' hu true
      · exact fun _ hx => hx.2
      · exact fun i x hx => ht i (mem_univ _) x hx.1

end Ramsey.Local
