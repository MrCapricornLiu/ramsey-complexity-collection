module
public import Ramsey.CliqueScale.Volume

/-! # Greedy selection on every layer of the palette -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueScale

variable {k b s j : ℕ} {U : Finset (Fin k)}

def separated (s : ℕ) (A : Finset (Finset (Fin k))) :=
  ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → s ≤ (X \ Y).card

theorem saturated (U : Finset (Fin k)) (s b : ℕ) (h : 0 < s) :
    ∃ A ⊆ U.powersetCard b, separated s A ∧
      U.powersetCard b ⊆ A.biUnion (fun X => ball X s) := by
  let W := ((U.powersetCard b).powerset).filter (separated s)
  have hn : W.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [separated]⟩⟩
  obtain ⟨A,ha,hmax⟩ := W.exists_max_image Finset.card hn
  obtain ⟨hs,hA⟩ := mem_filter.mp ha
  have hs' := mem_powerset.mp hs
  refine ⟨A,hs',hA,fun Y hY => ?_⟩
  have he : ∀ X ∈ A, X.card = Y.card := fun X hx =>
    (mem_powersetCard.mp (hs' hx)).2.trans (mem_powersetCard.mp hY).2.symm
  by_contra hn
  have far : ∀ X ∈ A, s ≤ (X \ Y).card := fun X hx =>
    le_of_not_gt fun hlt => hn (mem_biUnion.mpr ⟨X,hx,in_ball X (he X hx) hlt⟩)
  have hnew : Y ∉ A := fun hy => by simpa [h.not_ge] using far Y hy
  have had : insert Y A ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hY hs'),?_⟩
    intro X hx Z hz hxz
    rcases mem_insert.mp hx with heX|hxA <;> rcases mem_insert.mp hz with heZ|hzA
    · exact False.elim (hxz (heX.trans heZ.symm))
    · rw [heX,card_sdiff_comm (he Z hzA).symm]
      exact far Z hzA
    · rw [heZ]
      exact far X hxA
    · exact hA _ hxA _ hzA hxz
  have hc := hmax _ had
  rw [card_insert_of_notMem hnew] at hc
  omega

theorem packing : PackingGoal := by
  intro k b s j hk hs hl hj hjb
  let D := j^b ⌈/⌉ k^(2*s)
  have gain : j^b ≤ k^(2*s) * D :=
    (ceilDiv_le_iff_le_mul (pow_pos hk _)).mp (le_refl D)
  have dp : 0 < D := by
    by_contra! hd
    rw [show D = 0 by omega,mul_zero] at gain
    exact (pow_pos hj b).not_ge gain
  refine ⟨D,dp,gain,?_⟩
  intro U hu
  obtain ⟨A,ha,hs',hc⟩ := saturated U s b hs
  · have he : D ≤ A.card := by
      apply (ceilDiv_le_iff_le_mul (pow_pos hk _)).mpr
      calc
        j^b ≤ (U.powersetCard b).card := by rw [card_powersetCard,hu]; exact counting hj _ _ le_rfl
        _ ≤ _ := card_le_card hc
        _ ≤ _ := card_biUnion_le
        _ ≤ ∑ _ ∈ A, k^(2*s) := sum_le_sum fun X _ => ball_size X hk hs hl
        _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
    obtain ⟨p⟩ := Embedding.nonempty_of_card_le
      (show Fintype.card (Fin D) ≤ Fintype.card A by simpa using he)
    exact ⟨fun i => p i,fun i => mem_powersetCard.mp (ha (p i).property),
      fun i l h => hs' _ (p i).property _ (p l).property (fun h' => h (p.injective (Subtype.ext h')))⟩

end Ramsey.CliqueScale
