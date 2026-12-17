module
public import Ramsey.CoreLocal.Early

/-! # Sliding cutoffs in an injectively ordered position set -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I : Type} [Fintype I] {π : I → ℕ} {j : I} {r s : ℕ}

def prefixSet (π : I → ℕ) (r : ℕ) : Finset I := univ.filter fun i => π i < r

def band (π : I → ℕ) (r s : ℕ) : Finset I :=
  univ.filter fun i => r ≤ π i ∧ π i < r+s

theorem prefix_disjoint (π : I → ℕ) (r s : ℕ) : Disjoint (prefixSet π r) (band π r s) := by
  simp only [disjoint_left, prefixSet, band, mem_filter, mem_univ, true_and]
  exact fun _ hi h => (not_lt.mpr h.1) hi

theorem prefix_before (hj : j ∈ band π r s) : prefixSet π r ⊆ before π univ j := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ i, lt_of_lt_of_le (mem_filter.mp hi).2 (mem_filter.mp hj).2.1⟩

theorem prefix_missing (hπ : OrderOn univ π) (hj : j ∈ band π r s) :
    (before π univ j \ prefixSet π r).card ≤ s := by
  calc
    _ ≤ (Ico r (r+s)).card := by
      refine card_le_card_of_injOn π ?_ (hπ.1.mono (coe_subset.mpr (subset_univ _)))
      intro i hi
      rw [mem_coe, mem_Ico]
      simp only [mem_coe, before, prefixSet, mem_sdiff, mem_filter, mem_univ, true_and] at hi
      exact ⟨not_lt.mp hi.2, lt_trans hi.1 (mem_filter.mp hj).2.2⟩
    _ = s := by simp

private theorem times_in_band (hπ : OrderOn univ π) (hs : s ≤ π j) :
    s ≤ ((range (Fintype.card I + 1)).filter (fun r => r ≤ π j ∧ π j < r+s)).card := by
  have h := hπ.2 j
  rw [card_univ] at h
  calc
    _ = (Ico (π j + 1 - s) (π j + 1)).card := by rw [Nat.card_Ico]; omega
    _ ≤ _ := by
      apply card_le_card
      intro r hr
      simp only [mem_Ico] at hr
      simp only [mem_filter, mem_range]
      omega

theorem windows_cover (hπ : OrderOn univ π) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hz : ∀ i, π i < s → b i = 0) :
    s * (∑ i, b i) ≤ ∑ r ∈ range (Fintype.card I + 1), ∑ i ∈ band π r s, b i := by
  simp only [band, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hi : π i < s
  · simp [hz i hi]
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (times_in_band hπ (not_lt.mp hi))) (hb i)

end Ramsey.CoreLocal
