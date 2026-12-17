module
public import Ramsey.CliqueCover.Goal

/-! # Counting tables on a fixed set of columns -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CliqueCover

variable {I : Type} [DecidableEq I] [Fintype I] {M m s : ℕ}

abbrev Row (I : Type) (M : ℕ) := I → Fin M
abbrev Table (I : Type) (M s : ℕ) := Fin s → Row I M

/-- Rows avoiding a specified value on all the selected columns. -/
def avoid (S : Finset I) (v : Fin M) : Finset (Row I M) :=
  Fintype.piFinset fun i => if i ∈ S then univ.erase v else univ

theorem mem_avoid {S : Finset I} {v : Fin M} {r : Row I M} :
    r ∈ avoid S v ↔ ∀ i ∈ S, r i ≠ v := by
  rw [avoid,Fintype.mem_piFinset]
  exact forall_congr' fun i => by by_cases h : i ∈ S <;> simp [h]

theorem card_avoid (hM : 2 ≤ M) (S : Finset I) (v : Fin M) :
    ((avoid S v).card:ℝ) =
      (1 - 1 / (M:ℝ))^S.card * (Fintype.card (Row I M):ℝ) := by
  have hpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have each (i : I) :
      ((if i ∈ S then univ.erase v else univ).card:ℝ) =
      (if i ∈ S then 1 - 1 / (M:ℝ) else 1) * M := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ite_eq_left hi, card_erase_of_mem (mem_univ _),
        card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
      field_simp
    · simp [hi]
  rw [avoid,Fintype.card_piFinset,Nat.cast_prod]
  simp_rw [each]
  rw [prod_mul_distrib, prod_ite_mem univ S (fun _ => 1 - 1 / (M:ℝ)),univ_inter,prod_const]
  simp [Row]

/-- Missing at least one alphabet value on S. -/
def miss (M : ℕ) (S : Finset I) : Finset (Row I M) :=
  univ.biUnion (avoid S)

theorem mem_miss {S : Finset I} {r : Row I M} :
    r ∈ miss M S ↔ ∃ v, ∀ i ∈ S, r i ≠ v := by
  simp [miss,mem_avoid]

theorem card_miss (hM : 2 ≤ M) (S : Finset I) :
    ((miss M S).card:ℝ) ≤
      ((M:ℝ) * (1 - 1 / (M:ℝ))^S.card) * (Fintype.card (Row I M):ℝ) := by
  have h : (miss M S).card ≤ ∑ v : Fin M, (avoid S v).card := card_biUnion_le
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_sum]
  simp [card_avoid hM,mul_assoc]

def bad (M s : ℕ) (S : Finset I) : Finset (Table I M s) :=
  Fintype.piFinset fun _ => miss M S

theorem mem_bad {S : Finset I} {T : Table I M s} :
    T ∈ bad M s S ↔ ∀ j, ∃ v, ∀ i ∈ S, T j i ≠ v := by
  rw [bad,Fintype.mem_piFinset]
  simp only [mem_miss]

theorem card_bad (hM : 2 ≤ M) (s : ℕ) (S : Finset I)
    (hp : (M:ℝ) * (1 - 1 / (M:ℝ))^S.card ≤ 1 / M) :
    ((bad M s S).card:ℝ) ≤
      (1 / (M:ℝ))^s * (Fintype.card (Table I M s):ℝ) := by
  rw [bad,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  have h := (card_miss hM S).trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h s).trans_eq ?_
  rw [mul_pow]
  simp [Table]

end Ramsey.CliqueCover
