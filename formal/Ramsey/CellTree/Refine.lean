module
public import Ramsey.CellTree.Goal

/-! # Splitting on cell labels and scanning the inputs inside a cell -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellTree

open Local Tree

variable {σ Z : Type} {A : Set (Query σ)} {d n : ℕ} {S : Set (Bits σ)}
    {p : Bits σ → Z} {B : Finset Z}

/-- Pay for each possible label only once. -/
lemma refine_labels (sep : Separates p d) (hc : ∀ x ∈ S, p x ∈ B)
    (hcells : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, p x = p y) → Tree A d T n) :
    Tree A d S (B.card*n) := by
  induction B using Finset.strongInductionOn generalizing S with
  | _ B ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      by_cases same : ∀ y ∈ S, p y = p x
      · exact (hcells _ Set.Subset.rfl fun y hy z hz =>
          (same _ hy).trans (same _ hz).symm).weaken
          (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨_,hc x hx⟩))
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
      rw [← e,Nat.add_mul]
      apply split_on (fun z => f (p z)) hq
      · exact ih L hl (fun _ hz => mem_filter.mpr ⟨hc _ hz.1,hz.2⟩)
          fun T ht => hcells T fun x hx => (ht hx).1
      · exact ih R hr (fun _ hz => mem_filter.mpr ⟨hc _ hz.1,hz.2⟩)
          fun T ht => hcells T fun x hx => (ht hx).1
    · exact Tree.empty h

lemma scan_inputs (t : Z → Bits σ → Prop)
    (hc : ∀ x ∈ S, ∃ z ∈ B, t z x)
    (test : ∀ z ∈ B, ∀ x ∈ S, t z x → ∃ P : Query σ, P.totalDegree ≤ d ∧
      ∀ y ∈ S, booleanEval P y ≠ 0 ↔ t z y)
    (leaf : ∀ z ∈ B, ∃ P ∈ A, ∀ y ∈ S, t z y → booleanEval P y = 1) :
    Tree A d S B.card := by
  induction B using Finset.induction_on generalizing S with
  | empty =>
    exact Tree.empty fun ⟨x,hx⟩ => by simpa using hc x hx
  | insert z B hz ih =>
    rw [card_insert_of_notMem hz]
    by_cases h : ∃ x ∈ S, t z x
    · obtain ⟨x,hx,ht⟩ := h
      obtain ⟨P,hP,he⟩ := test z (mem_insert_self _ _) x hx ht
      refine Tree.fork hP ?_ ?_
      · apply ih
        · intro y hy
          obtain ⟨u,hu,hy'⟩ := hc _ hy.1
          refine ⟨u,(mem_insert.mp hu).resolve_left ?_,hy'⟩
          rintro rfl
          exact (he _ hy.1).mpr hy' hy.2
        · intro u hu w hw htw
          obtain ⟨Q,hQ,he'⟩ := test u (mem_insert_of_mem hu) w hw.1 htw
          exact ⟨_,hQ,fun y hy => he' y hy.1⟩
        · intro u hu
          obtain ⟨Q,hQ,he'⟩ := leaf u (mem_insert_of_mem hu)
          exact ⟨_,hQ,fun y hy => he' y hy.1⟩
      · obtain ⟨Q,hQ,he'⟩ := leaf z (mem_insert_self _ _)
        exact .leaf hQ fun y hy => he' _ hy.1 ((he _ hy.1).mp hy.2)
    · refine Tree.weaken (ih ?_ ?_ ?_) (Nat.le_succ _)
      · intro x hx
        obtain ⟨u,hu,ht⟩ := hc _ hx
        refine ⟨u,(mem_insert.mp hu).resolve_left ?_,ht⟩
        rintro rfl
        exact h ⟨x,hx,ht⟩
      · exact fun u hu => test u (mem_insert_of_mem hu)
      · exact fun u hu => leaf u (mem_insert_of_mem hu)

end Ramsey.CellTree
