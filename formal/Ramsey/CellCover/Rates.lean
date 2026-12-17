module
public import Ramsey.CellCover.Trials

/-! # The two CellDag.rate parameters and the size of one batch -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellCover
open CellDag

variable {n w p k m : ℕ}

/-- Restricting the length of a segment can only improve the ratio. -/
theorem shorten (hn : n ≤ m) (h : 5^m ≤ k*4^m) : 5^n ≤ k*4^n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add,pow_add,← mul_assoc] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^t by positivity)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) t)).trans h

theorem length_ratio (hn : n ≤ 300*w) (p : ℕ) :
    (5^p)^n ≤ 2^(97*w*p)*(4^p)^n := by
  have hs : (5:ℕ)^300 ≤ 2^97*4^300 := by
    rw [show (300:ℕ) = 150+150 by decide,pow_add 5,pow_add 4]
    norm_num
  have ht := Nat.pow_le_pow_left hs (w*p)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at ht
  rw [← pow_mul,← pow_mul,show 97*w*p=97*(w*p) by ring]
  apply shorten _ ht
  exact (Nat.mul_le_mul_left p hn).trans_eq (by ring)

theorem rate_product (hp : p = 1 ∨ p = 2) : 10000*4^p = CellDag.rate p * 5^p := by
  rcases hp with rfl|rfl <;> norm_num [CellDag.rate]

/-- A batch has sufficiently many trials even for a full segment. -/
theorem batch (hp : p = 1 ∨ p = 2) (hn : n ≤ 300*w) :
    10000^n ≤ 2^(97*w*p) * (CellDag.rate p)^n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (4^p)^n by positivity)
  calc
    _ = (10000*4^p)^n := (mul_pow _ _ _).symm
    _ = (CellDag.rate p)^n * (5^p)^n := by rw [rate_product hp,mul_pow]
    _ ≤ (CellDag.rate p)^n * (2^(97*w*p)*(4^p)^n) := Nat.mul_le_mul_left _ (length_ratio hn p)
    _ = _ := by ring

theorem choices_eq (w p : ℕ) : choices w p = 2^(97*w*p) * 2^(w*p) := by
  rw [choices,← pow_add,show 98*w*p=97*w*p+w*p by ring]

end Ramsey.CellCover
