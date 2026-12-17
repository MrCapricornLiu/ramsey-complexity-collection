module
public import Ramsey.Local.Tree

@[expose] public section

/-! # Accounting for reachable leaves in a search

A query depends only on a label z. On a positive answer, identify z by
ordinary bit queries. On a negative answer, all labels that would have
given a positive answer can be removed from the remaining budget.
-/

noncomputable section
open scoped Classical
open Finset MvPolynomial
namespace Ramsey.Local.Tree

variable {σ Z : Type} {A : Set (Query σ)} {d n : ℕ} {S : Set (Bits σ)}
    {p : Bits σ → Z} {B : Finset Z}

def Queryable (d : ℕ) (f : Bits σ → Prop) : Prop :=
  ∃ P : Query σ, P.totalDegree ≤ d ∧ ∀ x, booleanEval P x ≠ 0 ↔ f x

def Separates (p : Bits σ → Z) (d : ℕ) : Prop :=
  ∀ x y, x ≠ y → ∃ f : Z → Prop, f x ∧ ¬ f y ∧ Queryable d (fun z => f (p z))

def Blame (A : Set (Query σ)) (p : Bits σ → Z) (S : Set (Bits σ)) (B : Finset Z) : Prop :=
  ∀ z ∈ B, ∃ P ∈ A, ∀ x ∈ S, p x = z → booleanEval P x = 1

/-- Determine one label among B, charging only those leaves that remain possible. -/
theorem identify (sep : Separates p d) (hb : Blame A p S B) (hc : ∀ x ∈ S, p x ∈ B) :
    Tree A d S B.card := by
  induction B using Finset.strongInductionOn generalizing S with
  | _ B ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      by_cases same : ∀ y ∈ S, p y = p x
      · obtain ⟨P,hP,h'⟩ := hb _ (hc x hx)
        exact (Tree.leaf hP (fun y hy => h' y hy (same y hy))).weaken
          (card_pos.mpr ⟨_,hc x hx⟩)
      push Not at same
      obtain ⟨y,hy,hne⟩ := same
      obtain ⟨f,hu,hv,hq⟩ := sep _ _ hne
      let L := B.filter (fun z => ¬ f z)
      let R := B.filter f
      have hl : L ⊂ B := ⟨filter_subset _ _,fun h =>
        (mem_filter.mp (h (hc y hy))).2 hu⟩
      have hr : R ⊂ B := ⟨filter_subset _ _,fun h =>
        hv (mem_filter.mp (h (hc x hx))).2⟩
      have e : L.card + R.card = B.card := by
        rw [Nat.add_comm]; exact card_filter_add_card_filter_not f
      rw [← e]
      apply split_on (fun z => f (p z)) hq
      · apply ih L hl
        · intro z hz
          obtain ⟨P,hP,h'⟩ := hb z (hl.1 hz)
          exact ⟨_,hP,fun t ht => h' t ht.1⟩
        · exact fun t ht => mem_filter.mpr ⟨hc _ ht.1,ht.2⟩
      · apply ih R hr
        · intro z hz
          obtain ⟨P,hP,h'⟩ := hb z (hr.1 hz)
          exact ⟨_,hP,fun t ht => h' t ht.1⟩
        · exact fun t ht => mem_filter.mpr ⟨hc _ ht.1,ht.2⟩
    · exact empty h

/-- On S, every label in B has a test whose positive answer certifies
membership in B. The continuation handles the case outside B. -/
theorem screen (sep : Separates p d) (hb : Blame A p S B)
    (h : ∀ z ∈ B, ∃ f : Z → Prop, f z ∧ Queryable d (fun x => f (p x)) ∧
      ∀ x ∈ S, f (p x) → p x ∈ B)
    (cont : ∀ T ⊆ S, (∀ x ∈ T, p x ∉ B) → Tree A d T n) :
    Tree A d S (n+B.card) := by
  induction B using Finset.strongInductionOn generalizing S with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with he|⟨z,hz⟩
    · rw [he,card_empty,add_zero]
      exact cont _ Set.Subset.rfl (by simp [he])
    obtain ⟨f,hf,hq,hs⟩ := h z hz
    let L := B.filter (fun y => ¬ f y)
    let R := B.filter f
    have hl : L ⊂ B := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hz)).2 hf⟩
    have e : L.card + R.card = B.card := by
      rw [Nat.add_comm]; exact card_filter_add_card_filter_not f
    rw [← e,← Nat.add_assoc]
    apply split_on (fun x => f (p x)) hq
    · apply ih L hl
      · intro y hy
        obtain ⟨P,hP,h'⟩ := hb y (hl.1 hy)
        exact ⟨_,hP,fun x hx => h' x hx.1⟩
      · intro y hy
        obtain ⟨g,hg,hq',hs'⟩ := h y (hl.1 hy)
        exact ⟨g,hg,hq',fun x hx he' => mem_filter.mpr ⟨hs' x hx.1 he',hx.2⟩⟩
      · intro T ht hu
        exact cont T (fun _ hx => (ht hx).1) fun x hx hb' =>
          hu x hx (mem_filter.mpr ⟨hb',(ht hx).2⟩)
    · apply identify (B:=R) sep
      · intro y hy
        obtain ⟨P,hP,h'⟩ := hb y (mem_filter.mp hy).1
        exact ⟨_,hP,fun x hx => h' x hx.1⟩
      · exact fun x hx => mem_filter.mpr ⟨hs x hx.1 hx.2,hx.2⟩

/-- Screen the same label set independently at a list of position pairs. -/
theorem scan {I : Type} (U : Finset I) (p : I → Bits σ → Z)
    (sep : ∀ i, Separates (p i) d) (hb : ∀ i, Blame A (p i) S B)
    (h : ∀ i, ∀ z ∈ B, ∃ f : Z → Prop, f z ∧ Queryable d (fun x => f (p i x)) ∧
      ∀ x ∈ S, f (p i x) → p i x ∈ B)
    (cont : ∀ T ⊆ S, (∀ i ∈ U, ∀ x ∈ T, p i x ∉ B) → Tree A d T n) :
    Tree A d S (n+U.card*B.card) := by
  induction U using Finset.induction_on generalizing S with
  | empty =>
    simpa using cont S Set.Subset.rfl (by simp)
  | insert i U hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_mul,one_mul,← Nat.add_assoc]
    apply screen (sep i) (hb i) (h i)
    intro T ht hu
    apply ih
    · intro j z hz
      obtain ⟨P,hP,h'⟩ := hb j z hz
      exact ⟨_,hP,fun x hx => h' x (ht hx)⟩
    · intro j z hz
      obtain ⟨f,hf,hq,hs⟩ := h j z hz
      exact ⟨f,hf,hq,fun x hx => hs x (ht hx)⟩
    · intro V hv hw
      apply cont V (hv.trans ht)
      intro j hj x hx
      rcases mem_insert.mp hj with rfl|hj
      · exact hu x (hv hx)
      · exact hw j hj x hx

end Ramsey.Local.Tree
