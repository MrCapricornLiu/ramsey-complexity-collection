module
public import Ramsey.ReserveJanson.StorageGoal

/-! # Counting admissible cells and the records that store their bits -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem storage : StorageGoal := by
  intro H I V _ _ _ q L D left right hc
  have row (h : H) (p : I × I) (b : V) :
      (univ.filter fun a => D h p a b).card * L ≤ q := by
    rw [Nat.mul_comm]
    by_cases he : ∃ a, D h p a b
    · obtain ⟨a,ha⟩ := he
      obtain ⟨c,_,hb⟩ := hc.common h p a b ha
      refine le_trans (Nat.mul_le_mul_left L (card_le_card ?_)) (hc.balanced h p c)
      intro x hx
      obtain ⟨d,hx',hd⟩ := hc.common h p x b (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, hx'.trans (hd.symm.trans hb)⟩
    rw [filter_eq_empty_iff.mpr (fun a _ ha => he ⟨a, ha⟩), card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  have per (h : H) (p : I × I) :
      (univ.filter fun t : V × V => D h p t.1 t.2).card ≤ q ^ 2 / L := by
    apply (Nat.le_div_iff_mul_le hc.positive).mpr
    rw [card_filter, Fintype.sum_prod_type_right, sum_mul]
    calc
      _ ≤ ∑ _b : V, q := by
        refine sum_le_sum fun b _ => ?_
        simpa only [card_filter] using row h p b
      _ = Fintype.card V * q := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right q hc.size
  have allCells (h : H) : (cells D h).card ≤ Fintype.card I ^ 2 * (q ^ 2 / L) := by
    rw [cells, card_filter, Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _p : I × I, q ^ 2 / L := by
        refine sum_le_sum fun p _ => ?_
        simpa only [card_filter] using per h p
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, sq (Fintype.card I)]
  refine ⟨per, allCells, ?_⟩
  simp only [Book, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  calc
    _ ≤ ∑ _h : H, 2 ^ (Fintype.card I ^ 2 * (q ^ 2 / L)) :=
      sum_le_sum fun h _ => Nat.pow_le_pow_right (by decide) (allCells h)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-- One code for the optional name fields uses at most 2m+1 bits, including
the option to discard the name. -/
theorem header_card (m k q : ℕ) (hk : k * q ≤ 2 ^ m) :
    Fintype.card (Header m k q) ≤ 2 ^ (2 ^ m * (2 * m + 1) + 2 * k ^ 2 + 1) := by
  have hname : (k * (q * 2 ^ m) + 1) ^ (2 ^ m) ≤ 2 ^ (2 ^ m * (2 * m + 1)) := by
    rw [Nat.mul_comm (2 ^ m), pow_mul]
    apply Nat.pow_le_pow_left
    have hm := Nat.mul_le_mul_right (2 ^ m) hk
    have hp : 0 < (2 : ℕ) ^ m * 2 ^ m := by positivity
    rw [← Nat.mul_assoc, pow_succ, two_mul, pow_add]
    omega
  have hmatrix : 2 ^ (k * k) * (2 ^ (k * k) * 2) = 2 ^ (2 * k ^ 2 + 1) := by
    rw [pow_succ, two_mul, pow_add, sq]
    ring
  simp only [Header, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rw [Nat.add_assoc, pow_add, hmatrix]
  exact Nat.mul_le_mul_right _ hname

private theorem transfer_card {α : Type} {a b : Fintype α} {n : ℕ}
    (h : @Fintype.card α a ≤ n) : @Fintype.card α b ≤ n := by
  rwa [Subsingleton.elim b a]

theorem header : HeaderGoal := by
  intro m k q L D left right hk hc
  have ht := (storage _ _ _ q L D left right hc).2.2
  rw [Fintype.card_fin] at ht
  rw [bitCount, pow_add]
  exact transfer_card (ht.trans (Nat.mul_le_mul_right _ (header_card m k q hk)))

end Ramsey.ReserveJanson
