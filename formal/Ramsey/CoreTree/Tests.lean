module
public import Ramsey.CoreTree.Goal

/-! # The tests at a chosen position pair -/

@[expose] public section
noncomputable section
open Finset Function BinaryRamsey MvPolynomial
open scoped Classical BigOperators
namespace Ramsey.CoreTree
open Local Local.Search

variable {m d : ℕ} {g : RG m}

theorem query_pair (i : Pairs m) {P : Query (Pair m)} (hP : P.totalDegree ≤ d) :
    Tree.Queryable d (fun x => booleanEval P (readPair i x) ≠ 0) := by
  refine ⟨rename (view i) P, (totalDegree_rename_le _ _).trans hP, ?_⟩
  intro x
  simp [booleanEval,eval_rename,readPair,Function.comp_def]
  rfl

theorem diagonal_test (i : Pairs m) (hd : m ≤ d) :
    Tree.Queryable d (fun x => readPair i x ∈ diag m) := by
  let f (b : Fin m) : Query (Pair m) := 1 - (X (.inl b) - X (.inr b))
  have hdeg : (∏ b, f b).totalDegree ≤ d := by
    apply (totalDegree_finsetProd _ _).trans
    apply le_trans (b := ∑ _ : Fin m, 1)
    · apply sum_le_sum
      intro b _
      exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_sub _ _).trans (by simp)))
    · simpa using hd
  have h (z : Local.Point m) : z ∈ diag m ↔ booleanEval (∏ b, f b) z ≠ 0 := by
    rw [booleanEval, map_prod, prod_ne_zero_iff]
    simp only [Local.Search.diag,mem_filter,mem_univ,true_and,true_implies,_root_.funext_iff]
    apply forall_congr'
    intro b
    cases e : z (.inl b) <;> cases e' : z (.inr b) <;> simp [left,right,f,e,e']
  simp_rw [h]
  exact query_pair i hdeg

theorem pair_leaf (i : Pairs m) {S : Set (Assignment m)} {B : Finset (Local.Point m)}
    (h : ∀ z ∈ B, ∀ x ∈ S, Bad g (x none) z) :
    Tree.Blame (axioms g) (readPair i) S B := by
  intro z hz
  refine ⟨ramseyInput g i.1.1 i.1.2 (left z) (right z), ?_, ?_⟩
  · exact ⟨_,_,i.property.ne,_,_,rfl⟩
  intro x hx he
  rw [booleanEval_ramseyInput,ite_eq_left]
  exact ⟨congrArg left he,congrArg right he,h z hz x hx⟩

theorem off_test (hp : Pieces g d) (i : Pairs m) (c : Bool)
    {S : Set (Assignment m)} (hne : ∀ x ∈ S, readPair i x ∉ diag m)
    (z : Local.Point m) (hz : z ∈ off g c) :
    ∃ f : Local.Point m → Prop, f z ∧ Tree.Queryable d (fun x => f (readPair i x)) ∧
      ∀ x ∈ S, f (readPair i x) → readPair i x ∈ off g c := by
  obtain ⟨P,hd,he,hs⟩ := hp c z (.inr (mem_filter.mp hz).2.2)
  refine ⟨fun w => booleanEval P w ≠ 0, he.trans_ne one_ne_zero, query_pair i hd, ?_⟩
  intro x hx hP
  have hbad := hs (readPair i x) ((show ∀ r : ZMod 2, r ≠ 0 → r = 1 by decide) _ hP)
  have hdiff : left (readPair i x) ≠ right (readPair i x) :=
    fun h => hne x hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact mem_filter.mpr ⟨mem_univ _, hdiff, hbad.resolve_left hdiff⟩

theorem label_count (g : RG m) :
    (off g false).card + (off g true).card + (diag m).card = (2^m)^2 := by
  have h₁ : Disjoint (off g false) (off g true) := by
    apply disjoint_left.mpr
    intro z hf ht
    cases he : edge g (left z) (right z)
    · exact (mem_filter.mp hf).2.2 he
    · exact (mem_filter.mp ht).2.2 he
  have h₂ : Disjoint (off g false ∪ off g true) (diag m) := by
    apply disjoint_left.mpr
    intro z hz hd
    rcases mem_union.mp hz with hf|ht
    · exact (mem_filter.mp hf).2.1 (mem_filter.mp hd).2
    · exact (mem_filter.mp ht).2.1 (mem_filter.mp hd).2
  have h₃ : off g false ∪ off g true ∪ diag m = univ := by
    ext z
    by_cases h : left z = right z
    · simp [Local.Search.diag,h]
    cases e : edge g (left z) (right z) <;> simp [off,h,e]
  rw [← card_union_of_disjoint h₁, ← card_union_of_disjoint h₂, h₃]
  simp [Local.Point,Pair,pow_add,sq]

end Ramsey.CoreTree
