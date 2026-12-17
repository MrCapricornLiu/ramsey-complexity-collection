module
public import Ramsey.Palette.Patch

@[expose] public section
/-! # Each distinguished low coordinate costs one extra colour -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S J : Finset ι} {R : Finset C} {c d : C}
variable {i : ι} {f : Arr ι X F}

/-- We can glue a collection of legal sets missing one colour each. -/
def Cover (σ : X → C) (U : Submodule F (X → F)) (R : Finset C) (S J : Finset ι) : Prop :=
  ∀ f, (∀ c ∈ R, f ∈ mix U (board σ (R.erase c)) S J) → f ∈ mix U (board σ R) S J

private theorem simultaneous [Fintype X] (h : Rich σ U) (n : ℕ) :
    (∀ (R : Finset C) (S J : Finset ι) (i : ι), S.card + J.card < n →
      i ∈ S → J ⊆ S.erase i → S.card + J.card ≤ R.card →
        Detects U (board σ R) S i J) ∧
    (∀ (R : Finset C) (S J : Finset ι), S.card + J.card < n →
      J ⊆ S → S.card + J.card < R.card → Cover σ U R S J) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro R S J i hn hi hj hr f hf
      have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
      have he := Finset.card_erase_of_mem hi
      have hc := ih.2 R (S.erase i) J (by omega) hj (by omega)
      exact hc f fun c hcr => extend_low h hcr (fun hi' => Finset.notMem_erase _ _ (hj hi'))
        hf.1 hf.2
    intro R S J hn hj hr f hf
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
    obtain ⟨g,hg,w,hw,he⟩ := Submodule.mem_sup.mp (hf c hc)
    have hg' (d : C) (hd : d ∈ R) : g ∈ mix U (board σ (R.erase d)) S J := by
      let M := mix U (board σ (R.erase d)) S J
      have hm : w ∈ M := (show lows U J ≤ M from le_sup_right) hw
      have hh := M.sub_mem (hf d hd) hm
      rwa [← he, add_sub_cancel_right] at hh
    have hgr : g ∈ mix U (board σ R) S J := by
      apply reassemble hg
      intro i hi
      have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
      have hs := Finset.card_erase_of_mem hi
      have ht := Finset.card_le_card (Finset.erase_subset i J)
      have hc' := Finset.card_erase_of_mem hc
      apply ih.2 _ _ _ (by omega) (Finset.erase_subset_erase i hj) (by omega)
      intro d hd
      obtain ⟨hne,hdr⟩ := Finset.mem_erase.mp hd
      have hcd := Finset.mem_erase.mpr ⟨hne.symm, hc⟩
      rw [Finset.erase_right_comm]
      apply patch_one hcd (hg' d hdr)
      · exact vanish_mono F (fun _ hx => shrink_colours
          (Finset.erase_subset_erase c (Finset.erase_subset d R)) hx) hg
      intro hij
      have hpos' := Finset.card_pos.mpr (show J.Nonempty from ⟨i,hij⟩)
      have hj' := Finset.card_erase_of_mem hij
      have hd' := Finset.card_erase_of_mem hdr
      have hcd' := Finset.card_erase_of_mem hcd
      exact ih.1 _ _ _ _ (by omega) hi (Finset.erase_subset_erase i hj) (by omega)
    rw [← he]
    exact Submodule.add_mem _ hgr ((show lows U J ≤ mix U (board σ R) S J from le_sup_right) hw)

/-- Detection on the distinct-colour board, uniformly in the field. -/
theorem Rich.detects [Fintype X] (h : Rich σ U) (hi : i ∈ S) (hj : J ⊆ S.erase i)
    (hr : S.card + J.card ≤ R.card) : Detects U (board σ R) S i J :=
  (simultaneous h (S.card + J.card + 1)).1 _ _ _ _ (by omega) hi hj hr

theorem Rich.cover [Fintype X] (h : Rich σ U) (hj : J ⊆ S)
    (hr : S.card + J.card < R.card) : Cover σ U R S J :=
  (simultaneous h (S.card + J.card + 1)).2 _ _ _ (by omega) hj hr

theorem Rich.regular [Fintype X] (h : Rich σ U) (hr : 2*S.card ≤ R.card + 1) :
    Regular U (board σ R) S := by
  intro i hi J hj
  have := Finset.card_le_card hj
  have := Finset.card_erase_of_mem hi
  exact h.detects hi hj (by omega)

end Ramsey.Palette
