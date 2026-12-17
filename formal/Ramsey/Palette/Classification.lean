module
public import Ramsey.Palette.Pinned
public import Ramsey.Palette.Exhausted
public import Ramsey.Palette.ColourProject
public import Ramsey.Palette.Failure

@[expose] public section
/-! # Detection at every board size -/

noncomputable section
open Function Finset
open scoped Classical
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S T J : Finset ι} {R : Finset C} {i : ι} {q : ℕ}

omit [DecidableEq ι] [DecidableEq C] in
theorem empty_if_short (h : R.card < S.card) (x : ι → X) : ¬ (board σ R).K S x :=
  fun hx => h.not_ge (card_le_card_of_injOn _ hx.1 hx.2)

variable [Fintype X] [Nonempty X]

/-- With at least one legal full tuple, there is an exact numerical threshold. -/
theorem Rich.live (h : Rich σ U) (hu : (1 : X → F) ∈ U)
    (hi : i ∈ S) (hj : J ⊆ S.erase i) (hr : S.card ≤ R.card) :
    Detects U (board σ R) S i J ↔ S.card + J.card ≤ R.card := by
  refine ⟨fun hd => ?_,h.detects hi hj⟩
  let _ : Fintype C := Fintype.ofSurjective σ (h.surjective hu)
  by_contra! he
  exact plain_failure (plain_one C F) (fun _ h => h) hi hj hr he (h.plain_detects hu hd)

/-- All cardinalities, including both kinds of empty boards. -/
theorem Rich.classification (h : Rich σ U) (hu : (1 : X → F) ∈ U)
    (hi : i ∈ S) (hj : J ⊆ S.erase i) :
    Detects U (board σ R) S i J ↔
      R.card < (S.erase i).card ∨
      (R.card = (S.erase i).card ∧ (R.filter (fun c => ¬ FullAt σ U c)).card < J.card) ∨
      S.card + J.card ≤ R.card := by
  have hp := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have he := card_erase_of_mem hi
  rcases lt_trichotomy R.card (S.erase i).card with hlt | heq | hgt
  · refine ⟨fun _ => .inl hlt,fun _ f _ => ?_⟩
    exact (show vanish F _ ≤ mix U (board σ R) (S.erase i) J from le_sup_left)
      (fun x hx => False.elim (empty_if_short hlt x hx))
  · rw [h.exhausted hu hi hj heq]
    omega
  rw [h.live hu hi hj (by omega)]
  omega

/-- Exact interval for the codimension-one descent when there are enough
colours to fill the larger board. -/
theorem Rich.live_descent [Fintype ι] (h : Rich σ U) (hu : (1 : X → F) ∈ U)
    (hk : q < Fintype.card ι) (hr : q < R.card) :
    idealSpace (ι := ι) U (board σ R) (q+1) ⊓ widthSpace U q ≤
      idealSpace U (board σ R) q ↔ 2*q+1 ≤ R.card := by
  refine ⟨fun hd => ?_,fun he => descend fun S hs => h.regular (by omega)⟩
  obtain ⟨S,-,hs⟩ := exists_subset_card_eq (show q+1 ≤ (univ : Finset ι).card by
    rw [card_univ]; omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have he := (h.live (R := R) hu hi (Finset.Subset.refl _) (by omega)).mp
    (full_of_descent hu hs hi hd)
  have := card_erase_of_mem hi
  omega

end Ramsey.Palette
