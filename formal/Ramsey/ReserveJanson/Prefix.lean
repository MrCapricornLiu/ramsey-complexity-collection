module
public import Ramsey.ReserveJanson.Unordered

/-! # No monochromatic 2m-set with high probability -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem factorial_big {m : ℕ} (hm : 2 ≤ m) : 4 ^ m ≤ (2*m).factorial := by
  rcases hm.eq_or_lt with h|h
  · subst m
    decide
  rw [two_mul]
  apply le_trans _ Nat.factorial_mul_pow_le_factorial
  exact le_trans (Nat.pow_le_pow_left (show 4 ≤ m + 1 by omega) m)
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))

theorem prefix_card {m : ℕ} (hm : 2 ≤ m) :
    ((2 : ℕ)^m).choose (2*m) * 2^m ≤ 2^(2*m).choose 2 := by
  have he : m * (2*m) = m + (2*m).choose 2 := by
    have h : (m : ℝ) * (2*m) = m + ((2*m).choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    exact_mod_cast h
  have h := Nat.descFactorial_le_pow (2^m) (2*m)
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← pow_mul, he, pow_add] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  apply le_trans _ h
  rw [show 2^m * (((2 : ℕ)^m).choose (2*m) * 2^m) = 4^m * ((2 : ℕ)^m).choose (2*m) by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
    ring]
  exact Nat.mul_le_mul_right _ (factorial_big hm)

theorem prefix_bound : PrefixGoal := by
  intro m hm
  apply (unordered (Vert m) (2*m)).trans
  rw [show Fintype.card (Vert m) = 2^m by simp [Vert]]
  rw [inv_pow, ← div_eq_mul_inv, div_pow, one_pow, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast prefix_card hm) (by norm_num)

end Ramsey.ReserveJanson
