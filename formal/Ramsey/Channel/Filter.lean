module
public import Ramsey.Channel.Hash
public import Ramsey.Window.Weights

/-! # Filtering low weights without losing a chosen high word -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

open Window (light wt)

variable {I : Type} [Fintype I] {C : Code I} {q W : ℕ}

def low (C : Code I) (W : ℕ) := {z | z ∈ light C W ∧ z ≠ 0}

def keeps (C : Code I) (W : ℕ) (a : Check I q) :=
  ∀ z ∈ low C W, a z ≠ 0

def reduced (C : Code I) (W : ℕ) (a : Check I q) : Code I :=
  if keeps C W a then C ⊓ a.ker else ⊥

theorem reduced_le (C : Code I) (W : ℕ) (a : Check I q) : reduced C W a ≤ C := by
  unfold reduced
  split
  · exact inf_le_left
  exact bot_le

theorem reduced_distance (C : Code I) (W : ℕ) (a : Check I q) :
    Distance (reduced C W a) W := by
  intro z hz hn
  unfold reduced at hz
  split at hz
  · rename_i h
    have he : W ≤ wt z := by
      by_contra! hlt
      exact h z ⟨⟨hz.1,hlt.le⟩,hn⟩ hz.2
    exact Nat.cast_le.mpr he
  exact False.elim (hn hz)

theorem low_card {b : ℕ} (h : (light C W).ncard ≤ b) : (low C W).ncard ≤ b :=
  (Set.ncard_le_ncard (show low C W ⊆ light C W from fun _ h => h.1)).trans h

variable [Fintype (Check I q)]

theorem filter_probability (hB : 2 * (low C W).ncard ≤ 2^q)
    {z : I → K} (hz : z ∈ C) (hz' : W < wt z) :
    1 / (2 * 2^q : ℝ) ≤ 𝔼 a : Check I q, flag (z ∈ reduced C W a) := by
  have hn : z ≠ 0 := by
    rintro rfl
    simp [wt] at hz'
  let bad (a : Check I q) := a z = 0 ∧ ¬ keeps C W a
  let _ : Fintype (low C W) := Fintype.ofFinite _
  have hbad : (𝔼 a, flag (bad a)) ≤
      (Fintype.card (low C W) : ℝ) * ((2:ℝ)^q * 2^q)⁻¹ := by
    apply flag_union_bound _ (fun y : low C W => fun a => a z = 0 ∧ a y.val = 0)
    · intro a ha
      obtain ⟨ha,hk⟩ := ha
      unfold keeps at hk
      push Not at hk
      obtain ⟨y,hy,he⟩ := hk
      exact ⟨⟨y,hy⟩,ha,he⟩
    intro y
    have hne : z ≠ y.val := by
      intro he
      rw [he] at hz'
      exact hz'.not_ge y.property.1.2
    exact (two_mass z y.val hn y.property.2 hne).le
  rw [Set.fintypeCard_eq_ncard] at hbad
  have hc : 2 * ((low C W).ncard : ℝ) ≤ 2^q := by exact_mod_cast hB
  calc
    _ ≤ ((2:ℝ)^q)⁻¹ - ((low C W).ncard : ℝ) * ((2:ℝ)^q * 2^q)⁻¹ := by
      set u : ℝ := 2^q
      have : 0 < u := by unfold u; positivity
      field_simp
      linarith
    _ ≤ _ := by
      refine le_trans (sub_le_sub_left hbad _) ?_
      rw [← one_mass (q:=q) z hn,← expect_sub_distrib]
      apply expect_le_expect
      intro a _
      unfold bad reduced flag
      by_cases hk : keeps C W a <;> by_cases ha : a z = 0 <;> simp [hk,ha,hz,hn]

end Ramsey.Channel
