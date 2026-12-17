module
public import Ramsey.PruneScale.Rational
public import Ramsey.PruneScale.Refined

/-! # The degree threshold and a quantitative correction -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneScale
open Prune

variable {m d : ℕ}

theorem result (h : FiniteGoal) : Goal := threshold h

theorem bits_real (hm : 2 ≤ m) :
    ((bits m (Nat.log 2 m) + 3 : ℕ) : ℝ) ≤
      Real.logb 2 m + Real.logb 2 (Real.logb 2 m) + 4 := by
  have hl : 0 < Nat.log 2 m := Nat.log_pos (by decide) hm
  have hL : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by simpa using Real.natLog_le_logb m 2
  have hlog : Real.logb 2 (Nat.log 2 m) ≤ Real.logb 2 (Real.logb 2 m) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hL
  have hp : 1 ≤ m * Nat.log 2 m := Nat.mul_pos (by omega) hl
  have hx : 0 ≤ Real.logb ((2:ℕ):ℝ) ((m * Nat.log 2 m : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hp)
  have hh := Nat.ceil_lt_add_one hx
  rw [Real.natCeil_logb_natCast,Nat.cast_ofNat,Nat.cast_mul,
    Real.logb_mul (by positivity) (by positivity)] at hh
  rw [Nat.cast_add,Nat.cast_ofNat,bits]
  linarith

theorem real_cutoff (hm : 2 ≤ m)
    (hd : (d:ℝ) ≤ 2*m / (Real.logb 2 m + Real.logb 2 (Real.logb 2 m) + 4)) :
    d * (bits m (Nat.log 2 m) + 3) ≤ 2*m := by
  have hb := bits_real hm
  have hp : 0 < Real.logb 2 m + Real.logb 2 (Real.logb 2 m) + 4 :=
    lt_of_lt_of_le (by positivity) hb
  have h := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (d:ℝ))).trans
    ((le_div_iff₀ hp).mp hd)
  exact_mod_cast h

theorem real_window (h : FiniteGoal) :
    ∀ᶠ m : ℕ in atTop, ∀ d t : ℕ, Nat.log 2 m + 4 ≤ t → 512*t*Nat.log 2 m ≤ m →
      (d:ℝ) ≤ 2*m / (Real.logb 2 m + Real.logb 2 (Real.logb 2 m) + 4) →
        failure m d t ≤ (1/2:ℝ)^t := by
  filter_upwards [eventually_ge_atTop 2,refined_window h] with m hm hw
  exact fun d t ht hl hd => hw d t ht hl (real_cutoff hm hd)

/-- At leading constant two one still obtains a scale of order m/log m. -/
theorem real_bound (h : FiniteGoal) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      (d:ℝ) ≤ 2*m / (Real.logb 2 m + Real.logb 2 (Real.logb 2 m) + 4) →
        failure m d (m/(512*Nat.log 2 m)) ≤ (1/2:ℝ)^(m/(512*Nat.log 2 m)) := by
  filter_upwards [eventually_ge_atTop 2,corrected_bound h] with m hm hc
  exact fun d hd => hc d (real_cutoff hm hd)

end Ramsey.PruneScale
