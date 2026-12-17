module
public import Ramsey.CoreLocal.TrimGoal

/-! # Moving exceptional positions to the beginning of an order -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I : Type} [Fintype I] {π : I → ℕ}

theorem order_injective (hπ : OrderOn univ π) : Function.Injective π :=
  fun i j h => hπ.1 (mem_univ i) (mem_univ j) h

private theorem compress (σ : I → ℕ) (hσ : Function.Injective σ) :
    ∃ ρ : I → ℕ, OrderOn univ ρ ∧ ∀ i j, ρ i < ρ j → σ i < σ j := by
  let ρ (i : I) := (before σ univ i).card
  have hr (i j : I) (hij : σ i < σ j) : ρ i < ρ j := by
    have h : before σ univ i ⊆ before σ univ j := by
      intro t ht
      exact mem_filter.mpr ⟨mem_univ t, lt_trans (mem_filter.mp ht).2 hij⟩
    apply card_lt_card
    exact (ssubset_iff_of_subset h).mpr ⟨i, mem_filter.mpr ⟨mem_univ i,hij⟩, by simp [before]⟩
  have hf : Function.Injective ρ := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne (hσ.ne hn) with hl|hl
    · exact (hr i j hl).ne he
    · exact (hr j i hl).ne he.symm
  refine ⟨ρ, ⟨hf.injOn, fun i => Nat.lt_succ_of_le (card_filter_le _ _)⟩, ?_⟩
  intro i j h
  rcases lt_or_gt_of_ne (hσ.ne (ne_of_apply_ne ρ h.ne)) with hl|hl
  · exact hl
  · exact False.elim (not_lt.mpr h.le (hr j i hl))

/-- The predecessors of a moved position are exceptional. Any other position
can gain predecessors only from the exceptional set. -/
theorem front (hπ : OrderOn univ π) (Z : Finset I) :
    ∃ ρ : I → ℕ, OrderOn univ ρ ∧
      (∀ j ∈ Z, before ρ univ j ⊆ Z) ∧
      (∀ j, before ρ univ j ⊆ before π univ j ∪ Z) := by
  let σ (i : I) := if i ∈ Z then π i else π i + (univ : Finset I).card + 1
  have hσ : Function.Injective σ := by
    intro i j h
    have hi := hπ.2 i
    have hj := hπ.2 j
    apply order_injective hπ
    dsimp only [σ] at h
    split_ifs at h <;> omega
  obtain ⟨ρ,hρ,hr⟩ := compress σ hσ
  refine ⟨ρ,hρ,?_,?_⟩
  · intro j hj i hi
    by_contra hin
    have h := hr i j (mem_filter.mp hi).2
    have hl := hπ.2 j
    simp only [σ, ite_eq_left hj, ite_eq_right hin] at h
    omega
  · intro j i hi
    by_cases hz : i ∈ Z
    · exact mem_union_right _ hz
    · have h := hr i j (mem_filter.mp hi).2
      have hl := hπ.2 j
      refine mem_union_left _ (mem_filter.mpr ⟨mem_univ i, ?_⟩)
      simp only [σ, ite_eq_right hz] at h
      split_ifs at h <;> omega

end Ramsey.CoreLocal
