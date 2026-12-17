module
public import Ramsey.LayerRank.Exponential
public import Ramsey.LayerRank.Cuts

/-! # A single exponential estimate for the two sides of a cut -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} [LinearOrder I] {h : ℕ} {S P : Finset I}

/-- At the cut, the fixed rank for the second pass is the entire row rank
of the first pass. The mixed term exactly completes the quadratic. -/
theorem cost_fold (h p q d f : ℕ) (L : ℝ) :
    cost h 0 0 L p d + cost h 0 d L q f = cost h 0 0 L (p+q) (d+f) := by
  simp only [cost, edges_eq, Nat.cast_zero, Nat.cast_add]
  ring

def front (P : Finset I) (L : ℝ) (x : World I h) : ℝ :=
  two (cost h 0 0 L P.card (rk (lead false x) P))

theorem front_update (P : Finset I) {i : I} (hi : i ∉ P)
    (L : ℝ) (x : World I h) (p : Cell h 0) :
    front P L (update x i p) = front P L x ∧
      rk (lead false (update x i p)) P = rk (lead false x) P := by
  have he : rk (lead false (update x i p)) P = rk (lead false x) P := by
    rw [rk, rk, lead_update false x p hi]
  exact ⟨by rw [front, front, he], he⟩

theorem front_estimate [Fintype I] (hh : 0 < h) (P : Finset I) (L : ℝ) :
    (𝔼 x : World I h, front P L x * mark (clean x P)) ≤ rate h L ^ P.card := by
  have := cells_nonempty h 0 hh
  have he := expose hh false P ∅ ∅ (fun x => x) (fun _ => 1) (fun _ => 0) L
    (by simp) (by simp) (fun _ _ => by simp [prior]) (fun _ => zero_le_one)
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl,rfl⟩)
  simpa only [fee, front, union_empty, gain, rk_empty, Nat.sub_zero, card_empty,
    clean_empty, mark_of trivial, one_mul, Fintype.expect_const, mul_comm] using he

theorem combine_passes (x : World I h) (L : ℝ) (hp : P ⊆ S) :
    front P L x * fee true (S \ P) ∅ P (rk (lead false x) P) L x =
      mark (clean x S) * two (cost h 0 0 L S.card (S.card - atCut x S P)) := by
  have hd : rk (lead false x) P + rk (mate false x) (S \ P) = S.card - atCut x S P := by
    have := atCut_rank x hp
    omega
  have hc : P.card + (S \ P).card = S.card := by
    rw [Nat.add_comm, card_sdiff_add_card_eq_card hp]
  rw [front, fee, sdiff_union_of_subset hp, gain, union_empty, rk_empty, Nat.sub_zero,
    lead_true, card_empty, mul_left_comm, ← two_add, cost_fold, hd, hc]

theorem cut_exposure [Fintype I] (hh : 0 < h) (hp : P ∈ prefixes S) (L : ℝ) :
    (𝔼 x : World I h, mark (clean x S) *
      two (cost h 0 0 L S.card (S.card - atCut x S P))) ≤ rate h L ^ S.card := by
  have he := expose hh true (S \ P) ∅ P (fun x => x) (front P L)
    (fun x => rk (lead false x) P) L (disjoint_diff _ _) (empty_subset _)
    (fun _ hi => (reverse_prior hp hi).le) (fun _ => two_nn _)
    (fun _ hi x => (reverse_sep hp hi x).ge) (fun _ _ _ _ => rfl)
    (fun _ hi => front_update P (mem_sdiff.mp hi).2 L)
  simp_rw [combine_passes _ _ (pre_sub hp)] at he
  refine he.trans ((mul_le_mul_of_nonneg_right (front_estimate hh P L)
    (pow_nonneg (rate_pos hh _).le _)).trans ?_)
  rw [← pow_add, Nat.add_comm, card_sdiff_add_card_eq_card (pre_sub hp)]

/-- We can charge the maximal defect by summing over at most t+1 cuts.
There is no enumeration of full rank patterns. -/
theorem max_exposure [Fintype I] (hh : 0 < h) (S : Finset I) (L : ℝ) :
    (𝔼 x : World I h, mark (clean x S) *
      two (cost h 0 0 L S.card (S.card - defect x S))) ≤
      ((S.card:ℝ) + 1) * rate h L ^ S.card := by
  let F (x : World I h) (P : Finset I) := mark (clean x S) *
    two (cost h 0 0 L S.card (S.card - atCut x S P))
  have hu (x : World I h) : mark (clean x S) *
      two (cost h 0 0 L S.card (S.card - defect x S)) ≤ ∑ P ∈ prefixes S, F x P := by
    obtain ⟨P,hp,he⟩ := maximizing_pre x S
    rw [he]
    exact single_le_sum (f := F x) (fun _ _ => mul_nonneg (mark_nonneg _) (two_nn _)) hp
  refine (expect_le_expect fun x _ => hu x).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum fun _ hp => cut_exposure hh hp L).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (rate_pos hh _).le _)
  exact_mod_cast pre_card S

theorem tilt [Fintype I] (hh : 0 < h) (S : Finset I) (L σ K₀ : ℝ)
    (hb : ∀ z ≤ S.card, edges S.card + σ * (z:ℝ)^2 ≤
      cost h 0 0 L S.card (S.card-z) + K₀) :
    (𝔼 x : World I h, mark (clean x S) *
      two (edges S.card + σ * (defect x S : ℝ)^2)) ≤
        ((S.card:ℝ)+1) * rate h L ^ S.card * two K₀ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (max_exposure hh S L) (two_nn K₀))
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [mul_assoc, ← two_add]
  exact mul_le_mul_of_nonneg_left (two_mono (hb _ (defect_le x S))) (mark_nonneg _)

end Ramsey.LayerRank
