module
public import Ramsey.Local.Tree
public import Ramsey.ProductCover

@[expose] public section

/-! # Two simulations of polynomial query trees

Prune constant queries on the current set of assignments. Label each remaining
node with a clause whose falsifying set consists of the assignments reaching it.
The two children partition this set, so their falsity indicators add to that
of their parent. The leaf products therefore span every line of the proof.
-/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey.Local

open Parity (K Func)

/-- A tree derivation of a clause, indexed by its total number of nodes.
At a fork the two premise trees are charged separately, and their falsifying
sets partition the falsifying set of the conclusion. -/
inductive ClauseTree {σ : Type} (A : Set (Query σ)) (d : ℕ) :
    Line σ K → ℕ → Prop
  | leaf {C : Line σ K} {P : Query σ} (hb : Bound d C) (hp : P ∈ A)
      (hs : ∀ x, falsifies C x → booleanEval P x = 1) : ClauseTree A d C 1
  | fork {C D E : Line σ K} {l r : ℕ} (hb : Bound d C)
      (left : ClauseTree A d D l) (right : ClauseTree A d E r)
      (cover : ∀ x, falsifies C x ↔ falsifies D x ∨ falsifies E x)
      (disj : ∀ x, falsifies D x → falsifies E x → False) :
      ClauseTree A d C (l+r+1)

variable {σ : Type} {A : Set (Query σ)} {d n l r : ℕ} {C D E : Line σ K}

private theorem falsifies_insert (C : Line σ K) (P : Query σ) (x : Bits σ) :
    falsifies (insert P C) x ↔ falsifies C x ∧ booleanEval P x ≠ 0 := by
  rw [falsifies, Finset.forall_mem_insert, and_comm]
  rfl

private theorem Tree.prune {S : Set (Bits σ)} (h : Tree A d S n) (hs : S.Nonempty)
    (C : Line σ K) (hb : Bound d C) (hc : ∀ x, falsifies C x ↔ x ∈ S) :
    ∃ l, l+1 ≤ 2*n ∧ ClauseTree A d C l := by
  induction h generalizing C with
  | dead => exact (Set.not_nonempty_empty hs).elim
  | leaf hp hf => exact ⟨1, by decide, .leaf hb hp (fun x hx => hf x ((hc x).mp hx))⟩
  | weaken _ hle ih =>
    obtain ⟨m, hm, t⟩ := ih hs C hb hc
    exact ⟨m, by omega, t⟩
  | @fork S P l r hd _ _ ihl ihr =>
    by_cases hz : ∀ x ∈ S, booleanEval P x = 0
    · have he : {x ∈ S | booleanEval P x = 0} = S :=
        Set.ext fun x => ⟨And.left, fun h => ⟨h, hz x h⟩⟩
      rw [he] at ihl
      obtain ⟨m, hm, t⟩ := ihl hs C hb hc
      exact ⟨m, by omega, t⟩
    by_cases hn : ∀ x ∈ S, booleanEval P x ≠ 0
    · have he : {x ∈ S | booleanEval P x ≠ 0} = S :=
        Set.ext fun x => ⟨And.left, fun h => ⟨h, hn x h⟩⟩
      rw [he] at ihr
      obtain ⟨m, hm, t⟩ := ihr hs C hb hc
      exact ⟨m, by omega, t⟩
    push Not at hz hn
    let D := insert (1-P) C
    let E := insert P C
    have bd : Bound d D := by
      unfold Bound D
      rw [Finset.forall_mem_insert]
      exact ⟨(totalDegree_sub _ _).trans (max_le (by simp) hd), hb⟩
    have be : Bound d E := by
      unfold Bound E
      rw [Finset.forall_mem_insert]
      exact ⟨hd, hb⟩
    have hD (x) : falsifies D x ↔ x ∈ {x ∈ S | booleanEval P x = 0} := by
      have bit : ∀ y : K, 1-y ≠ 0 ↔ y = 0 := by decide
      unfold D
      rw [falsifies_insert, hc, show booleanEval (1-P) x = 1-booleanEval P x by
        simp [booleanEval], bit]
      rfl
    have hE (x) : falsifies E x ↔ x ∈ {x ∈ S | booleanEval P x ≠ 0} := by
      unfold E
      rw [falsifies_insert, hc]
      rfl
    obtain ⟨a, ha, tl⟩ := ihl hn D bd hD
    obtain ⟨b, hb', tr⟩ := ihr hz E be hE
    refine ⟨a+b+1, by omega, .fork hb tl tr ?_ ?_⟩
    · intro x
      rw [hc, hD, hE]
      simp only [Set.mem_ofPred_eq]
      tauto
    · intro x hx hy
      exact ((hE x).mp hy).2 ((hD x).mp hx).2

/-- With at most n reachable leaves, the pruned tree derives the empty clause
using at most 2n − 1 nodes. -/
theorem Tree.clauseTree (h : Tree A d Set.univ n) :
    ∃ l, l+1 ≤ 2*n ∧ ClauseTree A d ∅ l :=
  h.prune Set.univ_nonempty ∅ (by simp [Bound]) (by simp [falsifies])

namespace ClauseTree

/-- Place the two premise proofs on disjoint intervals, then append the inference.
Tracking all labels lets us use the same order for the product proof. -/
private theorem join (L : Prefix A d l) (R : Prefix A d r) (hb : Bound d C)
    (hl : L.Has D) (hr : R.Has E)
    (hc : ∀ x, falsifies C x ↔ falsifies D x ∨ falsifies E x) :
    ∃ P : Prefix A d (l+r+1), P.Has C ∧
      ∀ i, P.line i = C ∨ L.Has (P.line i) ∨ R.Has (P.line i) := by
  let both : Fin (l+r) → Line σ K := Fin.addCases L.line R.line
  let line : Fin (l+r+1) → Line σ K := Fin.snoc (α := fun _ => Line σ K) both C
  have left (i : Fin l) : line (i.castAdd r).castSucc = L.line i := by
    unfold line
    rw [Fin.snoc_castSucc]
    simp [both]
  have right (i : Fin r) : line (i.natAdd l).castSucc = R.line i := by
    unfold line
    rw [Fin.snoc_castSucc]
    simp [both]
  have top : line (Fin.last (l+r)) = C := Fin.snoc_last _ _
  have all (i) : line i = C ∨ L.Has (line i) ∨ R.Has (line i) := by
    induction i using Fin.lastCases with
    | last => exact .inl top
    | cast i =>
      induction i using Fin.addCases with
      | left i => exact .inr (.inl ⟨i, (left i).symm⟩)
      | right i => exact .inr (.inr ⟨i, (right i).symm⟩)
  have bound (i) : Bound d (line i) := by
    rcases all i with h | ⟨j, h⟩ | ⟨j, h⟩
    · rwa [h]
    · rw [← h]
      exact L.bound j
    · rw [← h]
      exact R.bound j
  refine ⟨⟨line, bound, ?_⟩, ⟨_, top⟩, all⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨j, hj⟩ := hl
    obtain ⟨k, hk⟩ := hr
    refine .inr ⟨_, _, Fin.castSucc_lt_last (j.castAdd r), Fin.castSucc_lt_last (k.natAdd l), ?_⟩
    rw [top, left, right, hj, hk]
    exact fun x => (hc x).mp
  | cast i =>
    induction i using Fin.addCases with
    | left i =>
      rw [left]
      rcases L.rule i with h | ⟨j, k, hj, hk, h⟩
      · exact .inl h
      refine .inr ⟨(j.castAdd r).castSucc, (k.castAdd r).castSucc, hj, hk, ?_⟩
      rwa [left, left]
    | right i =>
      rw [right]
      rcases R.rule i with h | ⟨j, k, hj, hk, h⟩
      · exact .inl h
      refine .inr ⟨(j.natAdd l).castSucc, (k.natAdd l).castSucc,
        Nat.add_lt_add_left hj l, Nat.add_lt_add_left hk l, ?_⟩
      rwa [right, right]

/-- A path clause is falsified exactly on the support of this product. -/
private def indicator (C : Line σ K) : Func σ :=
  ∏ P ∈ C, booleanEval P

private theorem indicator_ne (C : Line σ K) (x : Bits σ) :
    indicator C x ≠ 0 ↔ falsifies C x := by
  rw [indicator, Finset.prod_apply, Finset.prod_ne_zero_iff]
  rfl

private theorem indicator_add
    (hc : ∀ x, falsifies C x ↔ falsifies D x ∨ falsifies E x)
    (hd : ∀ x, falsifies D x → falsifies E x → False) :
    indicator C = indicator D + indicator E := by
  have one : ∀ y : K, y ≠ 0 → y = 1 := by decide
  have pos (B : Line σ K) (x : Bits σ) (h : falsifies B x) : indicator B x = 1 :=
    one _ ((indicator_ne B x).mpr h)
  have neg (B : Line σ K) (x : Bits σ) (h : ¬falsifies B x) : indicator B x = 0 :=
    not_ne_iff.mp ((indicator_ne B x).not.mpr h)
  funext x
  rw [Pi.add_apply]
  by_cases h : falsifies C x
  · rw [pos C x h]
    rcases (hc x).mp h with hD | hE
    · rw [pos D x hD, neg E x (hd x hD), add_zero]
    · rw [pos E x hE, neg D x (fun hD => hd x hD hE), zero_add]
  obtain ⟨hD, hE⟩ := not_or.mp ((hc x).not.mp h)
  rw [neg C x h, neg D x hD, neg E x hE, add_zero]

/-- Flatten the tree in postorder. The dictionary is a union of the leaf
dictionaries and does not charge a product for an internal node. -/
private theorem flatten (t : ClauseTree A d C l) :
    ∃ L : Prefix A d l, L.Has C ∧ ∃ T : Finset (Func σ), 2 * T.card ≤ l+1 ∧
      (∀ f ∈ T, Parity.IsProduct d f) ∧
      ∀ i, indicator (L.line i) ∈ Submodule.span K (T : Set (Func σ)) := by
  induction t with
  | @leaf C P hb hp hs =>
    let L : Prefix A d 1 := ⟨fun _ => C, fun _ => hb, fun _ => .inl ⟨P, hp, hs⟩⟩
    refine ⟨L, ⟨0, rfl⟩, {indicator C}, by simp, ?_, ?_⟩
    · intro f hf
      obtain rfl := Finset.mem_singleton.mp hf
      exact ⟨Query σ, C, booleanEval, fun q hq => booleanEval_mem_rm q (hb q hq), rfl⟩
    · intro i
      exact Submodule.subset_span (Finset.mem_singleton_self _)
  | @fork C D E l r hb _ _ hc hd ihl ihr =>
    obtain ⟨L, hl, U, hu, pu, su⟩ := ihl
    obtain ⟨R, hr, W, hw, pw, sw⟩ := ihr
    obtain ⟨P, hp, hall⟩ := join L R hb hl hr hc
    let T := U ∪ W
    let M := Submodule.span K (T : Set (Func σ))
    have inL (B) (h : L.Has B) : indicator B ∈ M := by
      obtain ⟨i, rfl⟩ := h
      exact Submodule.span_mono (show (U : Set (Func σ)) ⊆ T from
        fun _ h => Finset.mem_union.mpr (.inl h)) (su i)
    have inR (B) (h : R.Has B) : indicator B ∈ M := by
      obtain ⟨i, rfl⟩ := h
      exact Submodule.span_mono (show (W : Set (Func σ)) ⊆ T from
        fun _ h => Finset.mem_union.mpr (.inr h)) (sw i)
    refine ⟨P, hp, T, ?_, ?_, ?_⟩
    · have : T.card ≤ U.card + W.card := Finset.card_union_le _ _
      omega
    · intro f hf
      exact (Finset.mem_union.mp hf).elim (pu f) (pw f)
    · intro i
      rcases hall i with h | h | h
      · rw [h, indicator_add hc hd]
        exact M.add_mem (inL D hl) (inR E hr)
      · exact inL _ h
      · exact inR _ h

/-- Read off the ordinary semantic proof in the same number of nodes. -/
theorem respc (t : ClauseTree A d ∅ l) : Nonempty (ResPC A d l) := by
  obtain ⟨L, ⟨i, hi⟩, _⟩ := t.flatten
  exact ⟨⟨L.line, L.bound, L.rule, i, by simp [hi, falsifies]⟩⟩

/-- Keep the same nodes and share a single product per leaf. -/
theorem products [Fintype σ] (t : ClauseTree A d ∅ l) :
    ∃ π : Parity.ProductProof (Parity.SupportedBy (booleanEval '' A)) d l,
      2 * π.used.card ≤ l+1 := by
  obtain ⟨L, ⟨i, hi⟩, T, hT, hp, hs⟩ := t.flatten
  have test (f : T) : ∃ B ≤ Parity.V σ d, Parity.zeroTest B = f.val := by
    obtain ⟨ι, U, p, h, he⟩ := hp f f.property
    rw [he]
    exact Parity.product_test U p h
  choose B hb he using test
  let e := T.equivFin
  let atom := fun j => B (e.symm j)
  have hrange : Set.range (fun j => Parity.zeroTest (atom j)) = (T : Set (Func σ)) := by
    ext f
    constructor
    · rintro ⟨j, rfl⟩
      change Parity.zeroTest (B (e.symm j)) ∈ T
      rw [he]
      exact (e.symm j).property
    · intro hf
      exact ⟨e ⟨f, hf⟩, by simp [atom, he]⟩
  have hπ : Nonempty (Parity.DepthFour (Parity.SupportedBy (booleanEval '' A)) d T.card l) := by
    refine ⟨⟨atom, fun _ => hb _, fun j => indicator (L.line j), ?_, ?_,
      ⟨i, by simp [hi, indicator]⟩⟩⟩
    · intro j
      rw [hrange]
      exact hs j
    · intro j
      rcases L.rule j with ⟨p, h, h'⟩ | ⟨a, b, ha, hb, h⟩
      · refine .inl ⟨_, ⟨p, h, rfl⟩, fun x hx => ?_⟩
        exact (h' x ((indicator_ne _ _).mp hx)).trans_ne one_ne_zero
      · refine .inr ⟨a, b, ha, hb, fun x hx => ?_⟩
        exact (h x ((indicator_ne _ _).mp hx)).imp
          (indicator_ne _ _).mpr (indicator_ne _ _).mpr
  obtain ⟨π⟩ := hπ
  obtain ⟨D, _, hD⟩ := π.products
  exact ⟨D, (Nat.mul_le_mul_left 2 hD).trans hT⟩

end ClauseTree

/-- A degree-d query tree gives a semantic resolution proof of degree d. -/
theorem Tree.respc {σ : Type} {A : Set (Query σ)} {d n : ℕ} (h : Tree A d Set.univ n) :
    ∃ l, l+1 ≤ 2*n ∧ Nonempty (ResPC A d l) := by
  obtain ⟨l, hl, t⟩ := h.clauseTree
  exact ⟨l, hl, t.respc⟩

/-- The leaf budget bounds the number of distinct nonzero products across
the entire proof, including its intermediate sums. -/
theorem Tree.products {σ : Type} [Fintype σ] {A : Set (Query σ)} {d n : ℕ}
    (h : Tree A d Set.univ n) :
    ∃ l, ∃ π : Parity.ProductProof (Parity.SupportedBy (booleanEval '' A)) d l,
      π.used.card ≤ n := by
  obtain ⟨l, hl, t⟩ := h.clauseTree
  obtain ⟨π, hπ⟩ := t.products
  exact ⟨l, π, by omega⟩

end Ramsey.Local
