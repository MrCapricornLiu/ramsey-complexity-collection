module
public import Ramsey.Exposure.Nucleus

/-! # A lightly dependent pair outside the selected exceptional set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n : ℕ} {b : ℝ} {S A : Site n} {x : Labels (Fin n) t r}

theorem away_count (S A : Site n) (E : Finset (Site n)) :
    (pairs S ∩ E).card ≤ A.card*S.card +
      ((pairs S ∩ E).filter fun e => Disjoint A e).card := by
  let T := A.biUnion fun i => S.image fun j => ({i,j} : Site n)
  have ht : T.card ≤ A.card*S.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ A, S.card := sum_le_sum fun _ _ => card_image_le
      _ = _ := by simp
  have hs : pairs S ∩ E ⊆ T ∪ ((pairs S ∩ E).filter fun e => Disjoint A e) := by
    intro e he
    by_cases hd : Disjoint A e
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨he,hd⟩))
    obtain ⟨a,ha,hea⟩ := not_disjoint_iff.mp hd
    obtain ⟨hes,hc⟩ := mem_powersetCard.mp (mem_inter.mp he).1
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp hc
    apply mem_union.mpr
    left
    refine mem_biUnion.mpr ⟨a,ha,mem_image.mpr ?_⟩
    simp only [mem_insert,mem_singleton] at hea
    rcases hea with rfl|rfl
    · exact ⟨j,hes (by simp),rfl⟩
    exact ⟨i,hes (by simp),pair_comm _ _⟩
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right ht _))

theorem trigger (p : Setup t r n b) (hs : S.card = t) (hr : regular x S)
    (ha : 8*A.card ≤ t) (E : Finset (Site n))
    (he : (t:ℝ)^2/4 < ((pairs S ∩ E).card:ℝ)) :
    ∃ e ∈ pairs S ∩ E, Disjoint A e ∧ 8*(t:ℝ)*g x e ≤ b := by
  let F := (pairs S ∩ E).filter fun e => Disjoint A e
  have hc : (t:ℝ)^2/8 ≤ F.card := by
    have h := away_count S A E
    rw [hs] at h
    have h₁ : ((pairs S ∩ E).card:ℝ) ≤ A.card*(t:ℝ) + F.card := by exact_mod_cast h
    have h₂ : 8*(A.card:ℝ) ≤ t := by exact_mod_cast ha
    nlinarith [mul_le_mul_of_nonneg_right h₂ p.tpos.le]
  have hf : F ⊆ pairs S := (filter_subset _ _).trans inter_subset_left
  have hsum : (∑ e ∈ F, (g x e:ℝ)) ≤ 256*r*t := by
    exact_mod_cast (sum_le_sum_of_subset hf).trans (pairs_mass x hr)
  by_contra! hn
  have h : (∑ _e ∈ F, b) ≤ ∑ e ∈ F, 8*(t:ℝ)*g x e := by
    apply sum_le_sum
    intro e h
    exact (hn e (mem_filter.mp h).1 (mem_filter.mp h).2).le
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  have h₁ := mul_le_mul hc p.big_buffer
    (show (0:ℝ) ≤ 65536*r by positivity) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 8*t by positivity)
  have hp : 0 < (r:ℝ)*t^2 := mul_pos p.rpos (pow_pos p.tpos _)
  linarith only [h,h₁,h₂,hp]

end Ramsey.Exposure
