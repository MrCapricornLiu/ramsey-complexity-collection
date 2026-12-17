module
public import Ramsey.Exposure.Averages

/-! # Positive real powers and finite test weights -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {I : Type} {a b : ℝ} {t r : ℕ}

theorem pos (a : ℝ) : 0 < two a := by unfold two; positivity

theorem nn (a : ℝ) : 0 ≤ two a := (pos _).le

theorem mono (h : a ≤ b) : two a ≤ two b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem two_zero : two 0 = 1 := by simp [two]

theorem one_le (h : 0 ≤ a) : 1 ≤ two a := two_zero.symm.trans_le (mono h)

theorem two_add (a b : ℝ) : two (a+b) = two a * two b := Real.rpow_add (by norm_num) _ _

theorem two_neg (a : ℝ) : two (-a) = (two a)⁻¹ := Real.rpow_neg (by norm_num) _

theorem two_nat (t : ℕ) : two (t:ℝ) = (2:ℝ)^t := Real.rpow_natCast _ _

theorem two_mul_nat (a : ℝ) (t : ℕ) : two (a * (t:ℝ)) = (two a)^t :=
  Real.rpow_mul_natCast (by norm_num) _ _

theorem two_sum (T : Finset I) (f : I → ℝ) :
    two (∑ i ∈ T, f i) = ∏ i ∈ T, two (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [two_zero]
  | insert i T h ih => rw [sum_insert h,prod_insert h,two_add,ih]

theorem t_le (t : ℕ) : (t:ℝ) ≤ two (bits t) := by
  unfold bits
  rw [two_nat]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) t

theorem tp_le (t k : ℕ) : (t:ℝ)^k ≤ two (bits t * k) := by
  rw [two_mul_nat]
  exact pow_le_pow_left₀ (by positivity) (t_le _) _

theorem bits_nn (t : ℕ) : 0 ≤ bits t := by unfold bits; positivity

theorem w_nn [LinearOrder I] (S : Finset I) (x : Labels I t r) : 0 ≤ weight S x :=
  mul_nonneg (mark_nonneg _) (nn _)

theorem label_ne (ht : 2 ≤ t) (r : ℕ) : Nonempty (Lab t r) := by
  have h := cells_nonempty (t-1) 0 (by omega)
  exact ⟨fun _ => Classical.choice h⟩

end Ramsey.Exposure
