module
public import Ramsey.CellBands.Wallis

/-! # Integer inequalities for normalized peak coefficients -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBands
open CellTree CellDag

variable {r n : ℕ}

/-- For n at most m and r the floor of its ambient square root, the
peak has normalized mass at least 797/(1000 r). -/
theorem peak_lower (hr : 10000 ≤ r) (hn : n ≤ r^2+2*r) :
    797 * 2^n ≤ 1000*r*peak n := by
  have hr' : (10000:ℝ) ≤ r := by exact_mod_cast hr
  have hh : (10000:ℝ)*r ≤ (r:ℝ)^2 := by nlinarith only [hr',Nat.cast_nonneg (α:=ℝ) r]
  have hn' : (n:ℝ) ≤ (r:ℝ)^2+2*r := by exact_mod_cast hn
  have hu : (797:ℝ)^2 * (11/7 * ((n:ℝ)+2)) ≤ (1000*(r:ℝ))^2 := by
    linarith only [hr',hh,hn']
  have he : ((797:ℝ)*2^n)^2 ≤ (1000*(r:ℝ)*peak n)^2 := by
    calc
      _ = (797:ℝ)^2 * ((2:ℝ)^n)^2 := mul_pow _ _ _
      _ ≤ 797^2 * (11/7 * ((n:ℝ)+2) * (peak n:ℝ)^2) :=
        mul_le_mul_of_nonneg_left (lower_square n) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,mul_pow (1000*(r:ℝ))]
        exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  exact_mod_cast le_of_sq_le_sq he (by positivity)

/-- An upper bound used for central intervals in dimension m or 2m. -/
theorem peak_upper (hn : r^2 ≤ n) :
    5*r*peak n ≤ 4*2^n := by
  have hn' : (r:ℝ)^2 ≤ n := by exact_mod_cast hn
  have he : (5*(r:ℝ)*peak n)^2 ≤ ((4:ℝ)*2^n)^2 := by
    calc
      _ = (25*(r:ℝ)^2) * (peak n:ℝ)^2 := by ring
      _ ≤ (25*(n:ℝ)) * (peak n:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by norm_num)) (sq_nonneg _)
      _ ≤ _ := by linarith only [upper_square n]
  exact_mod_cast le_of_sq_le_sq he (by positivity)

end Ramsey.CellBands
