module
public import Ramsey.Triangular.RankGoal

/-! # Exponential notation and normalization of the uniform cell law -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {t h m : ℕ} {a b : ℝ}

theorem two_pos (a : ℝ) : 0 < two a := by unfold two; positivity

theorem two_nn (a : ℝ) : 0 ≤ two a := (two_pos _).le

theorem two_mono (h : a ≤ b) : two a ≤ two b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem two_add (a b : ℝ) : two (a + b) = two a * two b :=
  Real.rpow_add (by norm_num : (0:ℝ) < 2) _ _

theorem two_sub (a b : ℝ) : two (a - b) = two a / two b :=
  Real.rpow_sub (by norm_num : (0:ℝ) < 2) _ _

theorem two_neg (a : ℝ) : two (-a) = (two a)⁻¹ :=
  Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) _

theorem two_pow (a : ℝ) (m : ℕ) : (two a)^m = two (a*m) :=
  (Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) a m).symm

@[simp] theorem two_zero : two 0 = 1 := by simp [two]
@[simp] theorem two_one : two 1 = 2 := by simp [two]
@[simp] theorem two_nat (m : ℕ) : two m = (2:ℝ)^m := Real.rpow_natCast _ _

theorem two_sum {I : Type} (s : Finset I) (f : I → ℝ) :
    two (∑ i ∈ s, f i) = ∏ i ∈ s, two (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, two_add, ih]

@[simp] theorem edges_zero : edges 0 = 0 := by simp [edges]
theorem edges_succ (m : ℕ) : edges (m+1) = edges m + m := by
  simp [edges, Nat.choose_succ_succ, add_comm]

theorem edges_eq (m : ℕ) : edges m = ((m:ℝ)^2 - m)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [edges_succ, ih]
    push_cast
    ring

theorem bits_ge (ht : 2 ≤ t) : 1 ≤ bits t := by
  have he := Nat.le_pow_clog (by decide : 1 < 2) t
  have hp : 1 ≤ Nat.clog 2 t := by
    by_contra! hn
    rw [show Nat.clog 2 t = 0 by omega, pow_zero] at he
    omega
  unfold bits
  exact_mod_cast hp

theorem pow_bits (t : ℕ) : (t:ℝ) ≤ two (bits t) := by
  rw [bits, two_nat]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) t

theorem dim_room (ht : 4 ≤ t) : 2 * (t:ℝ) ≤ (2:ℝ)^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have he : t+1-1 = t-1+1 := by omega
    have hp : (4:ℝ) ≤ t := by exact_mod_cast ht
    rw [he, pow_succ]
    push_cast
    linarith

def adjust (h : ℕ) : ℝ := (2:ℝ)^h / (2^h - 1)

def rate (h : ℕ) (L : ℝ) : ℝ := adjust h * (1 + two (-L))

theorem two_le_pow (hh : 0 < h) : (2:ℝ) ≤ (2:ℝ)^h := by
  simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hh

theorem adjust_pos (hh : 0 < h) : 0 < adjust h :=
  div_pos (by positivity) (by linarith [two_le_pow hh])

theorem adjust_le (hh : 0 < h) : adjust h ≤ 2 := by
  unfold adjust
  rw [div_le_iff₀ (by linarith [two_le_pow hh])]
  linarith [two_le_pow hh]

theorem rate_pos (hh : 0 < h) (L : ℝ) : 0 < rate h L :=
  mul_pos (adjust_pos hh) (by linarith [two_pos (-L)])

theorem ratio_power {x : ℝ} (hx : 2 ≤ x) (hm : 2 * (m:ℝ) ≤ x) :
    (x/(x-1))^m ≤ 2 := by
  have hp : 0 < x := by linarith
  have he : x/(x-1) = (1 + (-(1/x)))⁻¹ := by
    rw [← sub_eq_add_neg, one_sub_div hp.ne', inv_div]
  have h₁ : 1/x ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h₂ : (m:ℝ) * (1/x) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  have h₃ := one_add_mul_le_pow (by linarith : -2 ≤ -(1/x)) m
  have h₄ : 1/2 ≤ (1 + -(1/x))^m := by linarith
  rw [he, inv_pow, inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

theorem rate_power (ht : 4 ≤ t) (hm : m ≤ t) :
    rate (t-1) (bits t+1)^m ≤ 4 := by
  have hp : (4:ℝ) ≤ t := by exact_mod_cast ht
  have hm' : (m:ℝ) ≤ t := by exact_mod_cast hm
  have h₁ := dim_room ht
  have h₂ : 2 * (t:ℝ) ≤ two (bits t+1) := by
    rw [two_add, two_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_bits _) (by norm_num)
  have ha : adjust (t-1)^m ≤ 2 := ratio_power (by linarith) (by linarith)
  have hb : (1 + two (-(bits t+1)))^m ≤ 2 := by
    refine le_trans ?_ (ratio_power (x := two (bits t+1)) (by linarith) (by linarith))
    refine pow_le_pow_left₀ (add_nonneg zero_le_one (two_nn _)) ?_ _
    rw [two_neg]
    generalize two (bits t+1) = x at *
    have hx : 0 < x := by linarith
    rw [le_div_iff₀ (by linarith)]
    field_simp
    linarith
  rw [rate, mul_pow]
  exact (mul_le_mul ha hb (pow_nonneg (add_nonneg zero_le_one (two_nn _)) _) (by norm_num)).trans
    (by norm_num)

theorem adjust_count (hh : 0 < h) :
    adjust h * (Fintype.card (Cell h 0) : ℝ) = two (2*(h:ℝ)-1) := by
  have hp : (2:ℝ)^h - 1 ≠ 0 := by linarith [two_le_pow hh]
  have he := cell_card h 0
  rw [pow_zero, mul_one] at he
  rw [two_sub, two_mul, two_add, two_nat, two_one, adjust]
  field_simp
  linarith [congrArg (fun z : ℝ => (2:ℝ)^h * z) he]

theorem avg_count (hh : 0 < h) {P : Cell h 0 → Prop} {a : ℝ}
    (hp : (∑ p, mark (P p)) ≤ two (2*(h:ℝ) - 1 + a)) :
    (𝔼 p, mark (P p)) ≤ adjust h * two a := by
  have := cells_nonempty h 0 hh
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity), mul_right_comm,
    adjust_count hh, ← two_add]
  exact hp

end Ramsey.LayerRank
