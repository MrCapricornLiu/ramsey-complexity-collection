module
public import Ramsey.Triangular.Model

/-! # Real powers for the counting estimates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

theorem tp (a : ℝ) : 0 < two a := by unfold two; positivity

theorem tm {a b : ℝ} (h : a ≤ b) : two a ≤ two b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem ts : StrictMono two :=
  fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h

@[simp] theorem tz : two 0 = 1 := Real.rpow_zero _
@[simp] theorem tone : two 1 = 2 := Real.rpow_one _

theorem ta (a b : ℝ) : two (a+b) = two a * two b :=
  Real.rpow_add (by norm_num) _ _

theorem td (a b : ℝ) : two (a-b) = two a / two b :=
  Real.rpow_sub (by norm_num) _ _

theorem tn (k : ℕ) : two k = 2^k := Real.rpow_natCast _ _

theorem tpow (a : ℝ) (k : ℕ) : (two a)^k = two (a*k) := by
  unfold two
  rw [Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]

theorem epoly (k : ℕ) : edges k = (k:ℝ)*((k:ℝ)-1)/2 := Nat.cast_choose_two _ _

theorem one_two {a : ℝ} (h : 0 ≤ a) : 1 ≤ two a := tz ▸ tm h

theorem bits_nonneg (t : ℕ) : 0 ≤ bits t := Nat.cast_nonneg _

theorem bits_lower {t : ℕ} (ht : 2 ≤ t) : 1 ≤ bits t := by
  unfold bits
  exact_mod_cast show 1 ≤ Nat.clog 2 t from calc
    1 = Nat.clog 2 2 := by decide
    _ ≤ _ := Nat.clog_mono_right _ ht

theorem two_bits (t : ℕ) : (t:ℝ) ≤ two (bits t) := by
  rw [bits, tn]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) t

theorem power_bits (t j : ℕ) : (t:ℝ)^j ≤ two ((j:ℝ)*bits t) := by
  rw [mul_comm, ←tpow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (two_bits t) _

theorem log_id {x : ℝ} (hx : 0 < x) : two (Real.logb 2 x) = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx

end Ramsey.Triangular
