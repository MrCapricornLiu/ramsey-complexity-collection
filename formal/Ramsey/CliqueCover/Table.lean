module
public import Ramsey.CliqueCover.Count

/-! # A table with at most m entirely missed columns -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CliqueCover

variable {M m s : ℕ}

abbrev Col (M m : ℕ) := Fin m → Fin M

def tests (M m : ℕ) : Finset (Finset (Col M m)) :=
  univ.powersetCard (m+1)

theorem card_tests (M m : ℕ) : (tests M m).card ≤ M^(m*(m+1)) := by
  rw [tests,card_powersetCard,pow_mul]
  simpa [Col] using Nat.choose_le_pow (Fintype.card (Col M m)) (m+1)

theorem card_bad_union (hM : 2 ≤ M) (s : ℕ)
    (hp : (M:ℝ) * (1 - 1 / (M:ℝ))^(m+1) ≤ 1 / M) :
    (((tests M m).biUnion (bad M s)).card:ℝ) ≤
      (M:ℝ)^(m*(m+1)) * ((1 / (M:ℝ))^s * Fintype.card (Table (Col M m) M s)) := by
  have hu : ((tests M m).biUnion (bad M s)).card ≤
      ∑ S ∈ tests M m, (bad M s S).card := card_biUnion_le
  apply (Nat.cast_le.mpr hu).trans
  rw [Nat.cast_sum]
  let b := (1 / (M:ℝ))^s * Fintype.card (Table (Col M m) M s)
  calc
    _ ≤ ∑ _ ∈ tests M m, b := by
      refine sum_le_sum fun S hS => card_bad hM s S ?_
      rwa [(mem_powersetCard.mp hS).2]
    _ = ((tests M m).card:ℝ) * b := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_tests M m)
      (show 0 ≤ b by unfold b; positivity)

def rows (m : ℕ) := m*(m+1)+1

theorem bad_union_lt (hM : 2 ≤ M)
    (hp : (M:ℝ) * (1 - 1 / (M:ℝ))^(m+1) ≤ 1 / M) :
    ((tests M m).biUnion (bad M (rows m))).card <
      Fintype.card (Table (Col M m) M (rows m)) := by
  let _ : NeZero M := ⟨by omega⟩
  have hm : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hpos : 0 < (M:ℝ) := by linarith
  have hcard : 0 < (Fintype.card (Table (Col M m) M (rows m)):ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Table (Col M m) M (rows m)))
  apply (Nat.cast_lt (α := ℝ)).mp
  apply (card_bad_union hM _ hp).trans_lt
  have hs : (M:ℝ)^(m*(m+1)) * (1 / (M:ℝ))^(rows m) = 1 / M := by
    rw [rows,pow_succ,← mul_assoc,← mul_pow,one_div,mul_inv_cancel₀ hpos.ne',one_pow,one_mul]
  rw [← mul_assoc,hs,one_div,inv_mul_eq_div]
  exact div_lt_self hcard hm

def missed (T : Table (Col M m) M s) (y : Fin s → Fin M) : Finset (Col M m) :=
  univ.filter fun i => ∀ j, T j i ≠ y j

theorem mem_missed {T : Table (Col M m) M s} {y : Fin s → Fin M} {i : Col M m} :
    i ∈ missed T y ↔ ∀ j, T j i ≠ y j := by simp [missed]

theorem missed_bound {T : Table (Col M m) M s}
    (hT : T ∉ (tests M m).biUnion (bad M s)) (y : Fin s → Fin M) :
    (missed T y).card ≤ m := by
  by_contra! h
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show m+1 ≤ (missed T y).card from h)
  have ht : S ∈ tests M m := mem_powersetCard.mpr ⟨subset_univ _,hc⟩
  exact hT (mem_biUnion.mpr ⟨S,ht,mem_bad.mpr
    (fun j => ⟨y j,fun i hi => mem_missed.mp (hs hi) j⟩)⟩)

/-- Every prospective word y is missed in all rows by at most m columns. -/
theorem exists_table (hM : 2 ≤ M)
    (hp : (M:ℝ) * (1 - 1 / (M:ℝ))^(m+1) ≤ 1 / M) :
    ∃ T : Table (Col M m) M (rows m), ∀ y, (missed T y).card ≤ m := by
  have hn : ¬ univ ⊆ (tests M m).biUnion (bad M (rows m)) := by
    intro hsub
    have hc := card_le_card hsub
    rw [card_univ] at hc
    exact (bad_union_lt hM hp).not_ge hc
  obtain ⟨T,_,hT⟩ := Finset.not_subset.mp hn
  exact ⟨T,missed_bound hT⟩

end Ramsey.CliqueCover
