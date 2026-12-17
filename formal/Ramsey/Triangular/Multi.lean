module
public import Ramsey.Triangular.Rare

/-! # An admissible plan from simultaneous projection bounds -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

variable {t r n : ℕ}

def shieldPlan (P : Shield t r n) : Plan t r n where
  expo := P.expose
  drop x _ := P.discard x
  error := exceptional P
  test S J _ := localTest P S J
  cost := cap t

theorem shieldPlan_ok {P : Shield t r n} {b : ℝ} (hp : Controlled P b)
    (x : Labels (Fin n) t r) (S : Site n)
    (hf : free x S) (hd : Disjoint S (P.discard x))
    (hr : ¬exceptional P x S)
    (e : Site n) (he : e ∈ pairs S) (he' : e ∉ P.expose x)
    (J : Site n) (hj : e ⊆ J) (hs : J ⊆ S) :
    localTest P S J x ∧ ((pairs J ∩ P.expose x).card:ℝ) ≤ cap t J.card := by
  have hr₀ : regular x S := by
    by_contra h
    exact hr ⟨hf,hd,Or.inl h⟩
  have hc : ((pairs S ∩ P.expose x).card:ℝ) ≤ (t:ℝ)^2 / 4 :=
    le_of_not_gt fun h => hr ⟨hf,hd,Or.inr h⟩
  refine ⟨⟨⟨hf,hr₀⟩,fun h => hp.available J x h (hd.mono_left hs)
    e (mem_powersetCard.mpr ⟨hj,(mem_powersetCard.mp he).2⟩) he'⟩,le_min ?_ ?_⟩
  · rw [edges,← ColourLoad.pair_card]
    exact_mod_cast card_le_card (inter_subset_left : pairs J ∩ P.expose x ⊆ pairs J)
  · apply le_trans _ hc
    exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (powersetCard_mono hs) Subset.rfl))

theorem shieldPlan_valid {D A : ℝ} (s : Scale t r n D A)
    (hb : RankBounds t D) (hr : 2 ≤ r) {P : Shield t r n}
    (hp : Controlled P (loss t r A)) : Admissible (shieldPlan P) where
  deletion := by simpa [shieldPlan] using hp.deletion
  rare := s.rare (s.exception_avg hp hb hr)
  cap := by
    intro x y S _ hf hd he _
    exact le_of_not_gt (fun h => he ⟨hf,hd,Or.inr h⟩)
  ordinary := by
    intro x y S _ hf hd he _ e h₁ h₂ J h₃ h₄ _
    exact shieldPlan_ok hp x S hf hd he e h₁ h₂ J h₃ h₄
  local_test := by
    intro S J e x y _ _ hs _ he hx
    exact ⟨⟨same_free he hx.1.1,same_regular he hx.1.2⟩,
      fun h => hp.depends _ _ _ (fun i hi => he i (hs hi)) (hx.2 h)⟩
  step := by
    intro S J e x hS he hs hk
    obtain ⟨he₁,he₂⟩ := mem_powersetCard.mp he
    exact s.meet hp x hb hr hS hs (he₂ ▸ card_le_card he₁) hk

end Ramsey.Triangular
