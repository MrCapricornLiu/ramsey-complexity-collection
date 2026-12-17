module
public import Ramsey.PruneWeight.Intervals

/-! # Matching truncation and its positive levels -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneWeight
open Signed Prune

variable {r n t j : ℕ} {M G : Finset (Edge r)} {ω : Bits r n} {f : Side r n → ℝ}

def kept (r t : ℕ) : Family r :=
  (edges r).powerset.filter fun G => (matching G).card ≤ t

theorem mem_kept : G ∈ kept r t ↔ G ⊆ edges r ∧ (matching G).card ≤ t := by
  simp [kept]

def level (r j : ℕ) : Family r :=
  (edges r).powerset.filter fun G => (matching G).card = j

theorem mem_level : G ∈ level r j ↔ G ⊆ edges r ∧ (matching G).card = j := by
  simp [level]

theorem level_zero (r : ℕ) : level r 0 = {∅} := by
  ext G
  rw [mem_level,card_eq_zero,matching_empty,mem_singleton]
  exact ⟨And.right,fun h => ⟨by simp [h],h⟩⟩

theorem level_in_kept (r : ℕ) (h : j ≤ t) :
    ((kept r t).filter fun G => (matching G).card = j) = level r j := by
  ext G
  rw [mem_filter,mem_kept,mem_level]
  exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,hh.2.le.trans h⟩,hh.2⟩⟩

theorem level_interval (hm : Packing M) (h : M.card = j) :
    ((level r j).filter fun G => matching G = M) = Finset.Icc M (allowed M) := by
  ext G
  rw [mem_filter,mem_level,mem_interval,← matching_interval hm]
  exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,by rw [hh.2,h]⟩,hh.2⟩⟩

theorem level_mass (hf : Low ω t f) (hj : 1 ≤ j) (hjt : j ≤ t) :
    |mass ω f (level r j)| ≤
      ((edges r).powersetCard j).card * (1/2:ℝ)^(48*t*j) := by
  have maps : ∀ G ∈ level r j, matching G ∈ (edges r).powersetCard j := by
    intro G hG
    obtain ⟨hs,hc⟩ := mem_level.mp hG
    exact mem_powersetCard.mpr ⟨(greedy G).sub.trans hs,hc⟩
  refine partition_bound matching maps (by positivity) ?_
  intro M hM hne
  obtain ⟨G,hG⟩ := hne
  obtain ⟨hg,he⟩ := mem_filter.mp hG
  have hp : Packing M := (matching_eq.mp he).pack
  have hc := (mem_powersetCard.mp hM).2
  have hu : M ⊆ allowed M := by
    have hG' := (matching_interval hp).mp ⟨(mem_level.mp hg).1,he⟩
    exact hG'.1.trans hG'.2
  rw [level_interval hp hc,← hc]
  exact low_interval hf hp (hc.symm ▸ hj) (hc.symm ▸ hjt) Subset.rfl hu Subset.rfl

theorem mass_levels (ω : Bits r n) (f : Side r n → ℝ) (t : ℕ) :
    mass ω f (kept r t) = ∑ j ∈ range (t+1), mass ω f (level r j) := by
  have maps : ∀ G ∈ kept r t, (matching G).card ∈ range (t+1) :=
    fun G hG => mem_range.mpr (Nat.lt_succ_of_le (mem_kept.mp hG).2)
  rw [mass_partition _ _ _ (fun G => (matching G).card) maps]
  exact sum_congr rfl fun j hj => congrArg (mass ω f) (level_in_kept _ (Nat.le_of_lt_succ
    (mem_range.mp hj)))

theorem constant_mass [NeZero n] (ω : Bits r n) : mass ω 1 (level r 0) = 1 := by
  simp [level_zero,mass,weight,term]

end Ramsey.PruneWeight
