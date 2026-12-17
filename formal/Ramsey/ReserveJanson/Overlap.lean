module
public import Ramsey.ReserveJanson.Global

/-! # Sizes and intersection estimates in the full name space -/

@[expose] public section
noncomputable section
open Finset BinaryRamsey
open scoped Classical BigOperators symmDiff
namespace Ramsey.ReserveJanson

variable {m : ℕ} {ε a b δ : ℝ} {g : RG m} {c : Bool} {U : Finset (Position m)}
    {R : Forbidden (3*m) (Vertex m)}

def area (m : ℕ) := (m : ℝ)^2 * ((2 : ℝ)^m)^2

theorem area_nonneg (m : ℕ) : 0 ≤ area m := by unfold area; positivity

structure Aligned (m : ℕ) (a : ℝ) (g : RG m) (c : Bool) (U : Finset (Position m))
    (T : Finset (ClauseIndex m)) : Prop where
  size : NearSize m a U
  cost : ((complete (edge g) c U).card : ℝ) ≤ (1+6*a) * area m
  shared : (1-4*a) * area m ≤ ((T ∩ complete (edge g) c U).card : ℝ)

theorem Accuracy.near (h : Accuracy m ε a b δ) (hu : NearSize m a U) :
    NearSize m ε U := by
  apply le_trans hu
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [h.loss,h.small,h.pos]

theorem Conditions.fee (d : Conditions m a b δ g)
    (ho : Opposite (edge g) c R) (hc : Covers R) : (1-δ) * area m < volume R := by
  unfold area
  rw [← mul_assoc]
  exact lt_of_not_ge fun h => d.lower ⟨c,R,ho,hc,h⟩

theorem Accuracy.capacity (h : Accuracy m ε a b δ) (d : Conditions m a b δ g)
    (hu : NearSize m a U) (c : Bool) : ((complete (edge g) c U).card : ℝ) ≤ (1+6*a) * area m := by
  have ha : 0 ≤ a := h.pos.le.trans h.small
  have h₂ : a^2 ≤ a := by nlinarith only [ha,h.limit]
  have h₃ : a^3 ≤ a := by linarith only [h₂,mul_le_mul_of_nonneg_left h₂ ha]
  have ht : ((2+a)^2/2) * (1/2+a) ≤ 1+6*a := by linarith only [ha,h₂,h₃]
  have hs : (U.card : ℝ) ≤ (2+a)*m := by linarith only [(abs_le.mp hu).2]
  have hk : (U.card.choose 2 : ℝ) ≤ ((2+a)^2/2) * (m:ℝ)^2 := by
    rw [Nat.cast_choose_two]
    have hl := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
    linarith only [hl,Nat.cast_nonneg (α := ℝ) U.card]
  apply (complete_count d.balance c U).trans
  rw [show Fintype.card (Vert m) = 2^m by simp [Vert]]
  push_cast
  apply (mul_le_mul_of_nonneg_right hk
    (show 0 ≤ (1/2+a) * ((2:ℝ)^m)^2 by positivity)).trans
  unfold area
  convert mul_le_mul_of_nonneg_right ht (show 0 ≤ (m:ℝ)^2 * ((2:ℝ)^m)^2 by positivity) using 1
  ring

theorem Accuracy.align (h : Accuracy m ε a b δ) (d : Conditions m a b δ g)
    (ho : Opposite (edge g) c R) (hc : Covers R) (hv : volume R ≤ (1+3*δ) * area m) :
    ∃ S : Finset (Position m), Aligned m a g c S (columns R) := by
  obtain ⟨S,hs,ht⟩ := h.outside d ho hc (by rwa [mul_assoc (1+3*δ)])
  refine ⟨S,hs,h.capacity d hs c,?_⟩
  have hn : 1 < (Fintype.card (Vertex m) : ℝ) := by
    rw [show Fintype.card (Vertex m) = 2^m by simp [Vertex]]
    push_cast
    exact h.size
  rw [inside_count ho hn]
  let N := (2 : ℝ)^m
  have hn' : 1 < N := h.size
  have hn0 : 0 < N * (N - 1) := by positivity
  have hfull : volume R = CoreCost.mass (globalRates R) univ * (N * (N - 1)) := by
    rw [all_rate, show Fintype.card (Vertex m) = 2^m by simp [Vertex]]
    push_cast
    exact (div_mul_cancel₀ _ hn0.ne').symm
  rw [show Fintype.card (Vertex m) = 2^m by simp [Vertex]]
  push_cast
  have ha : 0 ≤ a := h.pos.le.trans h.small
  have hd : N * (N-1) ≤ N^2 := by nlinarith
  have hp := mul_le_mul ht hd hn0.le (show 0 ≤ 3*a*(m:ℝ)^2 by positivity)
  have hf := d.fee ho hc
  rw [hfull] at hf
  have he : (1-a) * area m ≤ (1-δ) * area m :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left h.small 1) (area_nonneg m)
  have he' := he.trans hf.le
  unfold area at he' ⊢
  unfold N at hp he'
  linarith only [he',hp]

theorem symm_bound {X : Type} [DecidableEq X] (A B : Finset X) :
    ((A ∆ B).card : ℝ) ≤ A.card + B.card - 2 * (A ∩ B).card := by
  rw [symmDiff_def]
  have h : (A \ B ∪ B \ A).card + 2 * (A ∩ B).card ≤ A.card + B.card := by
    have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h₂
    have h₃ := card_union_le (A \ B) (B \ A)
    omega
  exact le_sub_iff_add_le.mpr (by exact_mod_cast h)

theorem Accuracy.selector (h : Accuracy m ε a b δ) (d : Conditions m a b δ g) :
    StableSelector m ε δ g := by
  intro c R ho hc hv
  have hδ := h.pos
  rw [mul_assoc (1+δ)] at hv
  change volume R ≤ (1+δ) * area m at hv
  have hv' := hv.trans (mul_le_mul_of_nonneg_right (show 1+δ ≤ 1+3*δ by linarith)
    (area_nonneg m))
  obtain ⟨S,hs⟩ := h.align d ho hc hv'
  refine ⟨S,h.near hs.size,(symm_bound _ _).trans ?_⟩
  rw [columns_count, mul_assoc ε]
  change _ ≤ ε * area m
  have he : δ + 14*a ≤ ε := by linarith only [h.pos,h.small,h.loss]
  linarith only [hv,hs.cost,hs.shared,mul_le_mul_of_nonneg_right he (area_nonneg m)]

end Ramsey.ReserveJanson
