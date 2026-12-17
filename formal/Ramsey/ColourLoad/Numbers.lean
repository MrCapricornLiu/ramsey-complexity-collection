module
public import Ramsey.ColourLoad.Tower

/-! # Uniform constants for the prefix and moment bounds -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards Ramsey.Triangular
namespace Ramsey.ColourLoad

section
theorem two_pos (x : ℝ) : 0 < two x := Real.rpow_pos_of_pos (by norm_num) _

theorem two_mono {x y : ℝ} (h : x ≤ y) : two x ≤ two y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem two_add (x y : ℝ) : two (x+y) = two x * two y :=
  Real.rpow_add (by norm_num) _ _

theorem two_sub (x y : ℝ) : two (x-y) = two x / two y :=
  Real.rpow_sub (by norm_num) _ _

theorem two_neg (x : ℝ) : two (-x) = (two x)⁻¹ :=
  Real.rpow_neg (by norm_num) _

theorem two_nat (m : ℕ) : two (m:ℝ) = (2:ℝ)^m := Real.rpow_natCast _ _

theorem two_pow (x : ℝ) (n : ℕ) : (two x)^n = two (x*n) :=
  (Real.rpow_mul_natCast (by norm_num) _ _).symm

theorem two_zero : two 0 = 1 := Real.rpow_zero _
theorem two_one : two 1 = 2 := Real.rpow_one _

theorem bits_bound (t : ℕ) : (t:ℝ) ≤ two (bits t) := by
  rw [bits,two_nat]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) t

theorem bits_nonneg (t : ℕ) : 0 ≤ bits t := by rw [bits]; positivity

theorem edge_formula (t : ℕ) : edges t = (t:ℝ)*((t:ℝ)-1)/2 := by
  unfold edges
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show (2:ℕ)=Nat.succ 1 by decide, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add,ih,Nat.cast_succ]
    ring

def rate (t r : ℕ) : ℝ := two (-8*(r:ℝ) - 10*bits t)
def stepCost (t r : ℕ) : ℝ := t * rate t r
def budget (t : ℕ) : ℝ := 1/(t:ℝ)^4
def unitCost (t : ℕ) : ℝ := 2 * two (-edges t + (t:ℝ)^2/4)
def price (t : ℕ) : ℝ := 2 * (t:ℝ)^4

theorem rate_pos (t r : ℕ) : 0 < rate t r := two_pos _
theorem stepCost_nn (t r : ℕ) : 0 ≤ stepCost t r :=
  mul_nonneg (by positivity) (rate_pos _ _).le

theorem unitCost_pos (t : ℕ) : 0 < unitCost t :=
  mul_pos (by norm_num) (two_pos _)

theorem budget_pos {t : ℕ} (ht : 0 < t) : 0 < budget t := by rw [budget]; positivity

theorem price_pos {t : ℕ} (ht : 0 < t) : 0 < price t := by rw [price]; positivity

theorem price_budget {t : ℕ} (ht : 0 < t) : price t * (budget t / 2) = 1 := by
  rw [price,budget]
  field_simp

end

section
theorem eventual_poly : ∀ᶠ t : ℕ in atTop, 4*(t:ℝ)^4 ≤ two ((t:ℝ)/16) := by
  have h : 1 < two (1/16) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 4 h).eventually
    (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))
  filter_upwards [ht] with t ht
  change (t:ℝ)^4 / two (1/16)^t < 1/4 at ht
  rw [two_pow,show (1/16:ℝ)*t = (t:ℝ)/16 by ring, div_lt_iff₀ (two_pos _)] at ht
  linarith

structure Large (t : ℕ) : Prop where
  atLeast : 8 ≤ t
  poly : 4*(t:ℝ)^4 ≤ two ((t:ℝ)/16)

theorem eventual_large : ∀ᶠ t : ℕ in atTop, Large t := by
  filter_upwards [eventually_ge_atTop 8,eventual_poly] with t ht hp
  exact ⟨ht,hp⟩

variable {t : ℕ}

theorem Large.t0 (a : Large t) : 0 < t := lt_of_lt_of_le (by decide) a.atLeast
theorem Large.t8 (a : Large t) : (8:ℝ) ≤ t := by exact_mod_cast a.atLeast
theorem Large.t1 (a : Large t) : (1:ℝ) ≤ t := le_trans (by norm_num) a.t8
theorem Large.pos (a : Large t) : (0:ℝ) < t := lt_of_lt_of_le (by norm_num) a.t1

theorem Large.labels (a : Large t) (r : ℕ) : Nonempty (Lab t r) := by
  have := cells_nonempty (t-1) 0 (by have := a.atLeast; omega)
  unfold Lab
  infer_instance

theorem Large.prefix_cap (a : Large t) :
    ((t:ℝ)^2+2)^t * unitCost t ≤ budget t/2 := by
  have h₀ := a.pos
  have h₂ : (t:ℝ)^2+2 ≤ two ((t:ℝ)/16) := by
    apply le_trans _ a.poly
    linarith [pow_le_pow_right₀ a.t1 (show 2 ≤ 4 by decide),one_le_pow₀ a.t1 (n:=4)]
  apply le_of_mul_le_mul_left _ (price_pos a.t0)
  rw [price_budget a.t0,unitCost,price]
  calc
    _ = (4*(t:ℝ)^4 * ((t:ℝ)^2+2)^t) * two (-edges t + (t:ℝ)^2/4) := by ring
    _ ≤ (two ((t:ℝ)/16) * two ((t:ℝ)/16)^t) * two (-edges t + (t:ℝ)^2/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul a.poly (pow_le_pow_left₀ (by positivity) h₂ _)
        (by positivity) (two_pos _).le) (two_pos _).le
    _ ≤ 1 := by
      rw [two_pow,← two_add,← two_add,← two_zero,edge_formula]
      apply two_mono
      nlinarith [a.t8]

theorem Large.unit_le (a : Large t) : unitCost t ≤ budget t := by
  have he : 1 ≤ ((t:ℝ)^2+2)^t := one_le_pow₀ (by nlinarith)
  apply le_trans (le_mul_of_one_le_left (unitCost_pos t).le he)
  exact a.prefix_cap.trans (half_le_self (budget_pos a.t0).le)

end

section
variable {t r n : ℕ}

theorem Large.budget_small (a : Large t) : budget t ≤ 1/4 := by
  exact one_div_le_one_div_of_le (by norm_num) (le_trans
    (show (4:ℝ) ≤ 8^4 by norm_num) (pow_le_pow_left₀ (by norm_num) a.t8 4))

theorem Large.all_small (a : Large t) : (t:ℝ)^2 * (2*budget t) ≤ 1/4 := by
  have ht := a.pos
  have he : (t:ℝ)^2 * (2*budget t) = 2/(t:ℝ)^2 := by rw [budget]; field_simp
  rw [he, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [a.t8]

theorem Large.total_small (a : Large t) :
    1/(t:ℝ) + 2/(t:ℝ)^2 + 1/4 < 1 := by
  have ht := a.pos
  have h₁ : 1/(t:ℝ) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) a.t8
  have h₂ : 2/(t:ℝ)^2 ≤ 2/8^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) a.t8 _
  linarith

theorem price_step (t r : ℕ) :
    price t * stepCost t r ≤ two (1+5*bits t -8*r -10*bits t) := by
  rw [price,stepCost,rate]
  calc
    _ = 2*(t:ℝ)^5 * two (-8*r - 10*bits t) := by ring
    _ ≤ 2*two (bits t)^5 * two (-8*r - 10*bits t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (bits_bound t) _) (by norm_num)) (two_pos _).le
    _ = _ := by
      rw [← two_one,two_pow,← two_add,← two_add]
      congr 1
      push_cast
      ring

theorem Large.moment_cost (a : Large t) (hr : 1 ≤ r) (hn : (n:ℝ) ≤ two (2*r*t)) :
    (price t)^t * ((n:ℝ)^2 * (stepCost t r)^t) ≤ 1/4 := by
  rw [mul_left_comm,← mul_pow]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hn 2)
    (pow_le_pow_left₀ (mul_nonneg (price_pos a.t0).le (stepCost_nn _ _)) (price_step t r) t)
    (pow_nonneg (mul_nonneg (price_pos a.t0).le (stepCost_nn _ _)) _) (sq_nonneg _))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he : (1:ℝ)/4 = two (-2) := by
    rw [two_neg,two]
    norm_num
  rw [two_pow,two_pow,← two_add,he]
  apply two_mono
  push_cast
  nlinarith [a.t8,mul_nonneg (bits_nonneg t) a.pos.le]

end



end Ramsey.ColourLoad
