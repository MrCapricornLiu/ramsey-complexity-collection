module
public import Ramsey.ReserveJanson.Overlap
public import Ramsey.ReserveJanson.FirstPositions
public import Ramsey.ReserveJanson.Selectors

/-! # Combining both selectors, including all collision clauses -/

@[expose] public section
noncomputable section
open Finset BinaryRamsey
open scoped Classical BigOperators symmDiff
namespace Ramsey.ReserveJanson

variable {m : ℕ} {ε a b δ : ℝ} {g : RG m} {T : Finset (ClauseIndex m)}

theorem covers_of_signed (h : ¬ ∃ x : Assignment m,
    ∀ t ∈ T, ∃ l ∈ Core.signed g t, x l.1 = l.2) : AllAssignments g T := by
  intro c x
  let y : Assignment m := fun z => z.elim c (fun p => x p.1 p.2)
  by_contra! hh
  apply h
  refine ⟨y, fun t ht => (Core.signed_clause g t y).mpr ?_⟩
  by_contra hy
  exact hh t ht ((sat_clause g y _ _ _ _).mp hy)

theorem selected_sub (g : RG m) (T : Finset (ClauseIndex m)) (c : Bool) :
    columns (selected g T c) ⊆ T := by
  rintro ⟨⟨⟨i,j⟩,hij⟩,u,v⟩ ht
  obtain ⟨_,_,_,hh⟩ := mem_columns.mp ht
  exact hh

theorem Conditions.index_le (d : Conditions m a b δ g) {u : ℕ}
    (hu : IsLeast (Core.coreSizes (Core.signed g)) u) : (u : ℝ) ≤ 2 * area m := by
  have ht : (u : ℝ) ≤ ((2*m).choose 2 : ℝ) * ((2 : ℝ)^m)^2 := by
    exact_mod_cast hu.2 (index_upper d.upper)
  apply ht.trans
  unfold area
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Nat.cast_choose_two]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem Accuracy.align_both (h : Accuracy m ε a b δ) (d : Conditions m a b δ g)
    (hc : AllAssignments g T) (hv : (T.card : ℝ) ≤ 2*(1+δ) * area m) (c : Bool) :
    ∃ U, Aligned m a g c U T := by
  have hf (c : Bool) : (1-δ) * area m < volume (selected g T c) :=
    d.fee (selector_opposite c) (selector_covers hc c)
  have ht : volume (selected g T c) ≤ (1+3*δ) * area m := by
    cases c <;> linarith only [selector_total g T, hf false, hf true, hv]
  obtain ⟨U,hu⟩ := h.align d (selector_opposite c) (selector_covers hc c) ht
  refine ⟨U,hu.size,hu.cost,hu.shared.trans ?_⟩
  exact_mod_cast card_le_card (inter_subset_inter (selected_sub g T c) (Subset.refl _))

theorem Accuracy.combine (h : Accuracy m ε a b δ) (hv : (T.card : ℝ) ≤ 2*(1+δ) * area m)
    {U : Bool → Finset (Position m)} (hu : ∀ c, Aligned m a g c (U c) T) :
    ((T ∆ (complete (edge g) false (U false) ∪ complete (edge g) true (U true))).card : ℝ)
      ≤ ε * area m := by
  let A := complete (edge g) false (U false)
  let B := complete (edge g) true (U true)
  have hd : Disjoint A B := complete_disjoint _ _ _
  have hi : Disjoint (T ∩ A) (T ∩ B) := hd.mono inter_subset_right inter_subset_right
  apply (symm_bound T (A ∪ B)).trans
  rw [card_union_of_disjoint hd, inter_union_distrib_left, card_union_of_disjoint hi]
  push_cast
  have hn : 2*δ + 28*a ≤ ε := by linarith only [h.loss,h.small]
  unfold A B
  linarith only [hv,(hu false).cost,(hu true).cost,(hu false).shared,(hu true).shared,
    mul_le_mul_of_nonneg_right hn (area_nonneg m)]

theorem Accuracy.core (h : Accuracy m ε a b δ) (d : Conditions m a b δ g) :
    StableCore m ε δ g := by
  intro T hT hc
  have hv : (T.card : ℝ) ≤ 2*(1+δ) * area m := by
    rcases hc with hc|⟨u,hu,hc⟩
    · unfold area
      rwa [← mul_assoc]
    have hp := h.pos
    apply hc.trans
    apply (mul_le_mul_of_nonneg_left (d.index_le hu) (by positivity : 0 ≤ 1+δ)).trans
    exact le_of_eq (by ring)
  choose U hu using h.align_both d (covers_of_signed hT) hv
  exact ⟨U,fun c => h.near (hu c).size,by rw [mul_assoc ε]; exact h.combine hv hu⟩

theorem Accuracy.stable (h : Accuracy m ε a b δ) (d : Conditions m a b δ g) :
    Stable m ε δ (simple g) := by
  intro σ g' hg'
  exact ⟨h.selector (d.reindex hg'), h.core (d.reindex hg')⟩

end Ramsey.ReserveJanson
