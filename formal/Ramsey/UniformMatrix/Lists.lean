module
public import Ramsey.UniformMatrix.WeightedCut

/-! # Transferring one compensation to arbitrary lists with partially forbidden coincidences -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {X V : Type} {L ρ : ℝ}

theorem weight_abs (R M : X → X → Prop) (x y : X) : |weight R M x y - 1| ≤ 1 := by
  unfold weight flag
  split_ifs <;> norm_num

theorem weight_marker (R M : X → X → Prop) (h : ∀ x y, R x y → ¬ M x y) (x y : X) :
    weight R M x y * flag (M x y) = 2 * flag (M x y) := by
  by_cases hr : R x y
  · simp [flag, h _ _ hr]
  · unfold weight flag
    split_ifs <;> norm_num

theorem marker_identity (R M : X → X → Prop) (x y : X) :
    2 * flag (M x y) = (flag (R x y) + flag (M x y)) + (weight R M x y - 1) := by
  unfold weight
  ring

private theorem mean_map (u : X ↪ V) (B : Finset X) (f : V → ℝ) :
    (𝔼 x ∈ B.map u, f x) = 𝔼 x ∈ B, f (u x) := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]

private theorem diag_error (u v : X ↪ V) (R : X → X → Prop)
    (B C : Finset X) (hL : 0 < L) (hB : L ≤ (B.card : ℝ)) (hC : L ≤ (C.card : ℝ)) :
    |𝔼 x ∈ B, 𝔼 y ∈ C, flag (R x y ∧ u x = v y)| ≤ 1/L := by
  have hn : B.Nonempty := card_pos.mp (by exact_mod_cast hL.trans_le hB)
  rw [abs_of_nonneg (expect_nonneg fun x _ => expect_nonneg fun y _ => by
    unfold flag
    split <;> norm_num)]
  refine expect_le hn fun x _ => ?_
  rw [expect_eq_sum_div_card]
  have hc : #{y ∈ C | R x y ∧ u x = v y} ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    exact v.injective ((mem_filter.mp hy).2.2.symm.trans (mem_filter.mp hz).2.2)
  have he (y : X) : flag (R x y ∧ u x = v y) = if R x y ∧ u x = v y then 1 else 0 := by
    by_cases h : R x y ∧ u x = v y <;> simp only [flag, h, ↓reduceIte]
  simp_rw [he]
  rw [sum_boole (fun y => R x y ∧ u x = v y)]
  refine (div_le_div_of_nonneg_right (by exact_mod_cast hc : (_ : ℝ) ≤ 1)
    (Nat.cast_nonneg C.card)).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) hL hC

private def imageMask (u v : X ↪ V) (R : X → X → Prop) (s t : V) : Prop :=
  s ≠ t ∧ ∃ x y, u x = s ∧ v y = t ∧ R x y

private theorem pull_image (u v : X ↪ V) (R : X → X → Prop) (x y : X) :
    imageMask u v R (u x) (v y) ↔ u x ≠ v y ∧ R x y := by
  simp [imageMask, u.injective.eq_iff, v.injective.eq_iff]

private theorem pull_rect (u v : X ↪ V) (R : X → X → Prop) (M : V → V → Prop)
    (hL : 0 < L) (h : ∀ B C : Finset V, L ≤ (B.card : ℝ) → L ≤ (C.card : ℝ) →
      |𝔼 x ∈ B, 𝔼 y ∈ C, (flag (M x y) - flag (imageMask u v R x y))| ≤ ρ) :
    Rectangular (weight R (fun x y => M (u x) (v y))) L (ρ + 1/L) := by
  intro B C hB hC
  have hh := h (B.map u) (C.map v) (by simpa) (by simpa)
  rw [mean_map] at hh
  simp_rw [mean_map, expect_sub_distrib] at hh
  have eq (x y : X) : weight R (fun x y => M (u x) (v y)) x y - 1 =
      (flag (M (u x) (v y)) - flag (imageMask u v R (u x) (v y))) -
        flag (R x y ∧ u x = v y) := by
    rw [pull_image]
    by_cases he : u x = v y <;> simp [weight, flag, he] <;> ring
  simp_rw [eq, expect_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add hh (diag_error u v R B C hL hB hC))

theorem AllScales.weighted {g : BitsGraph V} {c : Bool} {n : ℕ} {a : ℝ}
    (h : AllScales g c n a) (hn : 0 < n) :
    Weighted g c n a := by
  intro X _ u v R hr
  have hd (s t : V) (he : imageMask u v R s t) : s ≠ t ∧ edge g s t ≠ c := by
    obtain ⟨hst, x, y, rfl, rfl, hxy⟩ := he
    exact ⟨hst, (hr x y hxy).resolve_left hst⟩
  obtain ⟨M, hm, hM⟩ := h (imageMask u v R) hd
  refine ⟨fun x y => M (u x) (v y), fun x y => hm _ _, fun b hb => ?_⟩
  have hl : 0 < (n:ℝ)^b := by positivity
  have hw := pull_rect u v R M hl (hM b hb)
  exact hw.both (weight_abs _ _) hl (by positivity)

end Ramsey.UniformMatrix
