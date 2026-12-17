module
public import Ramsey.Palette.Classification
public import Ramsey.Palette.OrbitSum

@[expose] public section
/-! # The exact range of descent on separating boards -/

noncomputable section
open Function Finset
open scoped Classical
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S T J : Finset ι} {R : Finset C} {i : ι} {q : ℕ}

variable [Fintype ι]

omit [DecidableEq C] in
theorem width_filled (U : Submodule F (X → F)) (σ : X → C)
    (hr : R.card < q) (hq : q ≤ Fintype.card ι) :
    widthSpace (ι := ι) U q ≤ idealSpace U (board σ R) q := by
  refine iSup₂_le fun T ht f hf => ?_
  obtain ⟨S,hs,-,he⟩ := exists_subsuperset_card_eq (subset_univ T) ht (by simpa)
  refine part_le_ideal U (board σ R) he.le ⟨?_,mem_box.mpr ?_⟩
  · exact fun x hx => False.elim (empty_if_short (hr.trans_eq he.symm) x hx)
  · exact fun j hj => mem_box.mp hf j (fun h => hj (hs h))

variable [Fintype X] [Nonempty X]

/-- A compatible family of unnormalised local measures witnesses that
at level |R| the entire width space has not yet been filled. -/
theorem Rich.survives (h : Rich σ U) (hu : (1 : X → F) ∈ U)
    (hk : R.card ≤ Fintype.card ι) :
    ¬widthSpace (ι := ι) U R.card ≤ idealSpace U (board σ R) R.card := by
  obtain ⟨S,-,hs⟩ := exists_subset_card_eq (show R.card ≤ (univ : Finset ι).card by simpa)
  intro he
  rcases R.eq_empty_or_nonempty with hR | hr
  · subst R
    have hbox : (1 : Arr ι X F) ∈ boxSpace U S := mem_box.mpr fun _ _ _ => hu
    have hn := he (box_le_width U hs.le hbox)
    rw [card_empty, ideal_zero, Submodule.mem_bot] at hn
    exact one_ne_zero hn
  obtain ⟨f,hf,hneq⟩ := survives_plain (F := F) hr hs
  obtain ⟨P,hP,hv,hl⟩ := h.all_retraction (ι := ι) hu
  have hmap : idealSpace U (board σ R) R.card ≤
      (idealSpace (plain C F) (board id R) R.card).comap P := by
    refine iSup₂_le fun T ht g hg => ?_
    exact part_le_ideal _ _ ht ⟨hv _ _ _ hg.1,
      mem_box.mpr fun j hj => hl j g (mem_box.mp hg.2 j hj)⟩
  apply hneq
  rw [← hP f]
  apply hmap
  apply he
  apply box_le_width U hs.le
  refine mem_box.mpr fun j hj x => ?_
  have eq (v : X) : f (σ ∘ update x j v) = f (σ ∘ x) := by
    apply hf
    intro k hk
    simp only [comp_apply,update_of_ne (show k ≠ j from fun e => hj (e ▸ hk))]
  change (fun v => f (σ ∘ update x j v)) ∈ U
  simp only [eq]
  simpa [Pi.smul_def] using U.smul_mem (f (σ ∘ x)) hu

/-- At each genuine step of the filtration, descent holds either when
there are at least 2q+1 colours, or after the width space is exhausted. -/
theorem Rich.descent_iff (h : Rich σ U) (hu : (1 : X → F) ∈ U) (hk : q < Fintype.card ι) :
    idealSpace (ι := ι) U (board σ R) (q+1) ⊓ widthSpace U q ≤
      idealSpace U (board σ R) q ↔ R.card < q ∨ 2*q+1 ≤ R.card := by
  rcases lt_trichotomy R.card q with hlt | he | hgt
  · exact iff_of_true (inf_le_right.trans (width_filled U σ hlt hk.le)) (Or.inl hlt)
  · subst q
    refine iff_of_false (fun hd => h.survives hu hk.le (le_inf ?_ le_rfl |>.trans hd)) (by omega)
    have hstep : widthSpace (ι := ι) U R.card ≤ widthSpace U (R.card+1) :=
      iSup₂_le fun _ hs => box_le_width U (Nat.le_succ_of_le hs)
    exact hstep.trans (width_filled U σ (Nat.lt_succ_self _) hk)
  rw [h.live_descent hu hk hgt]
  omega

/-- Descent at every level through r (not just the top level). -/
theorem Rich.through_iff {r : ℕ} (h : Rich σ U) (hu : (1 : X → F) ∈ U)
    (hk : r ≤ Fintype.card ι) :
    (∀ q < r, idealSpace (ι := ι) U (board σ R) (q+1) ⊓ widthSpace U q ≤
      idealSpace U (board σ R) q) ↔ 2*r ≤ R.card + 1 := by
  constructor
  · intro hd
    by_contra! hn
    have hq : (R.card + 1)/2 < r := by omega
    have := (h.descent_iff hu (hq.trans_le hk)).mp (hd _ hq)
    omega
  · intro hr q hq
    exact (h.descent_iff hu (hq.trans_le hk)).mpr (Or.inr (by omega))

end Ramsey.Palette
