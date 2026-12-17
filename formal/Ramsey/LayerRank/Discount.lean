module
public import Ramsey.LayerRank.Pinned

/-! # Conditional cost after discounting the final rank loss -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} [LinearOrder I] {h t : ℕ} {A J S : Finset I} {i : I}

def imposed (x : World I h) (A J : Finset I) (i : I) : ℕ :=
  rk (lead false x) (A ∪ prior false J i) + rk (mate false x) (later false J i)

theorem impose_loss (x : World I h) (hAJ : Disjoint A J) (hi : i ∉ J) :
    A.card + J.card ≤ imposed x A J i + loss x (A ∪ J) := by
  have hp := prior_sub false J i
  have h₁ := nullity_mono (lead false x)
    (show A ∪ prior false J i ⊆ A ∪ J from union_subset_union_right hp)
  have h₂ := nullity_mono (mate false x)
    (show later false J i ⊆ A ∪ J from (later_sub _ _ _).trans subset_union_right)
  have h₃ := rk_nullity (lead false x) (A ∪ prior false J i)
  have h₄ := rk_nullity (mate false x) (later false J i)
  have h₅ : (prior false J i).card + (later false J i).card = J.card := by
    rw [prior_later _ _ hi, Nat.add_comm, card_sdiff_add_card_eq_card hp]
  have h₆ := card_union_of_disjoint (hAJ.mono_right hp)
  unfold imposed loss
  omega

def charge (x : World I h) (A J : Finset I) : ℝ :=
  edges (A.card+J.card) - A.card * (2 + (loss x (A ∪ J) : ℝ))

def discounted (x : World I h) (A J : Finset I) : ℝ :=
  mark (clean x (A ∪ J)) * two (charge x A J)

theorem charge_step (x : World I h) (p : Cell h 0)
    (hAJ : Disjoint A J) (hi : i ∉ J) (ha : i ∉ A) :
    charge (update x i p) (insert i A) J ≤ charge x A J + (imposed x A J i - 2 : ℝ) := by
  have h₀ : i ∉ A ∪ J := fun he => (mem_union.mp he).elim ha hi
  have hl : loss x (A ∪ J) ≤ loss (update x i p) (insert i (A ∪ J)) := by
    refine le_trans ?_ (loss_mono _ (subset_insert _ _))
    exact (loss_congr fun j hj => (update_of_ne (ne_of_mem_of_not_mem hj h₀) p x).symm).le
  have hl' : (loss x (A ∪ J) : ℝ) ≤ loss (update x i p) (insert i (A ∪ J)) := by
    exact_mod_cast hl
  have hd : (A.card:ℝ) + J.card ≤ (imposed x A J i : ℝ) + loss x (A ∪ J) := by
    exact_mod_cast impose_loss x hAJ hi
  rw [charge, charge, insert_union, card_insert_of_notMem ha,
    show A.card + 1 + J.card = A.card + J.card + 1 by omega, edges_succ]
  push_cast
  nlinarith only [hd, hl', mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg A.card)]

theorem discounted_step (hh : 0 < h) (x : World I h)
    (hAJ : Disjoint A J) (hi : i ∉ J) (ha : ∀ j ∈ A, before false j i) :
    (𝔼 p, discounted (update x i p) (insert i A) J) ≤ discounted x A J := by
  let P := fits (lead false x) (mate false x) (A ∪ prior false J i) (later false J i)
  let d := (imposed x A J i : ℝ)
  have hA : i ∉ A := fun hx => before_ne (ha i hx) rfl
  have h₀ : i ∉ A ∪ J := fun he => (mem_union.mp he).elim hA hi
  have hp (p : Cell h 0) : discounted (update x i p) (insert i A) J ≤
      (mark (clean x (A ∪ J)) * mark (P p)) * two (charge x A J + (d - 2)) := by
    unfold discounted
    refine mul_le_mul ?_ (two_mono (charge_step x p hAJ hi hA)) (two_nn _)
      (mul_nonneg (mark_nonneg _) (mark_nonneg _))
    rw [insert_union, ← mark_and]
    exact mark_mono fun he => ⟨clean_erase x p h₀ he, clean_fits x p ha he⟩
  have hu : (𝔼 p, mark (P p)) ≤ two (2 - d) := by
    unfold d imposed
    rw [Nat.cast_add, ← sub_sub]
    exact cell_loose hh _ _ _ _
  refine (expect_le_expect fun p _ => hp p).trans ?_
  rw [← expect_mul, ← mul_expect, mul_assoc, discounted]
  apply mul_le_mul_of_nonneg_left _ (mark_nonneg _)
  refine (mul_le_mul_of_nonneg_right hu (two_nn _)).trans ?_
  rw [← two_add, show 2 - d + (charge x A J + (d - 2)) = charge x A J by ring]

variable [Fintype I]

theorem discount_bound (hh : 0 < h) (x : World I h) (S J : Finset I) :
    (𝔼 y, discounted (pin J x y) (S \ J) J) ≤ two (edges J.card) := by
  have := cells_nonempty h 0 hh
  let F (T : Finset I) (y : World I h) := discounted (pin J x y) T J
  have step (i : I) (hi : i ∈ S \ J) (T : Finset I) (hT : T ⊆ S \ J)
      (ht : ∀ j ∈ T, before false j i) (y : World I h) :
      (𝔼 p, F (insert i T) (update y i p)) ≤ F T y * 1 := by
    have hn := (mem_sdiff.mp hi).2
    simp only [F, pin_update x y hn, mul_one]
    exact discounted_step hh (pin J x y) ((disjoint_diff _ _).mono_left hT) hn ht
  refine (sequential false (S \ J) F zero_le_one step).trans ?_
  rw [one_pow, mul_one]
  refine (expect_le_expect (g := fun _ => two (edges J.card)) ?_).trans_eq
    (Fintype.expect_const _)
  intro y _
  simp only [F, discounted, charge, card_empty, zero_add, Nat.cast_zero, zero_mul, sub_zero]
  exact mul_le_of_le_one_left (two_nn _) (by unfold mark; split <;> norm_num)

theorem one_large (ht : 4 ≤ t) (hS : S.card = t) (hJ : J ⊆ S)
    (x : World I (t-1)) :
    condAvg J x (fun y => mark (clean y S) * two (-((t:ℝ) - J.card) * loss y S)) ≤
      two (-edges t + edges J.card + 2*((t:ℝ)-J.card)) := by
  have hh : 0 < t-1 := by omega
  have hc := card_sdiff_add_card_eq_card hJ
  rw [hS] at hc
  have hm : ((S \ J).card : ℝ) + J.card = t := by exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (two_pos (edges t - 2*((t:ℝ)-J.card)))
  rw [← two_add, show -edges t + edges J.card + 2*((t:ℝ)-J.card) +
    (edges t - 2*((t:ℝ)-J.card)) = edges J.card by ring]
  refine le_trans ?_ (discount_bound hh x S J)
  rw [cond_eq, expect_mul]
  refine expect_le_expect fun y _ => ?_
  rw [discounted, charge, sdiff_union_of_subset hJ, hc, mul_assoc, ← two_add,
    show ((S \ J).card : ℝ) = t - (J.card:ℝ) by linarith]
  exact mul_le_mul_of_nonneg_left (two_mono (by linarith)) (mark_nonneg _)

end Ramsey.LayerRank
