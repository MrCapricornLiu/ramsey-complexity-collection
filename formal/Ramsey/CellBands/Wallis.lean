module
public import Ramsey.CellBands.Half

/-! # An exact Wallis identity for the peak in both parities -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBands
open CellTree CellDag

open Real.Wallis

/-- The Wallis product and the square of the central binomial
coefficient cancel the factorials. -/
theorem even_peak (k : ℕ) :
    (W k * (2*(k:ℝ)+1)) * ((2*k).choose k:ℝ)^2 = ((2:ℝ)^(2*k))^2 := by
  have hf : ((2*k).factorial:ℝ) = ((2*k).choose k:ℝ) * k.factorial * k.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
    rw [show 2*k-k=k by omega] at h
    exact_mod_cast h.symm
  have h0 : (0:ℝ) < (2*k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hw := (eq_div_iff (by positivity : ((2*k).factorial:ℝ)^2 * (2*(k:ℝ)+1) ≠ 0)).mp
    (W_eq_factorial_ratio k)
  rw [hf] at hw
  apply mul_right_cancel₀ (show (k.factorial:ℝ)^4 ≠ 0 by positivity)
  rw [← pow_mul,show 2*k*2=4*k by ring]
  convert hw using 1
  ring

/-- In an odd row the two central coefficients are equal, so the
normalized peak coincides with that in the next even row. -/
theorem peak_identity (n : ℕ) :
    (W ((n+1)/2) * (2*(((n+1)/2:ℕ):ℝ)+1)) * (peak n:ℝ)^2 = ((2:ℝ)^n)^2 := by
  let k := n/2
  rcases (show n = 2*k ∨ n = 2*k+1 by unfold k; omega) with h|h
  · have hc : (n+1)/2 = k := by omega
    rw [hc,show peak n = (2*k).choose k by change n.choose k = _; rw [h],h]
    exact even_peak k
  have hc : (n+1)/2 = k+1 := by omega
  have he : (2*(k+1)).choose (k+1) = 2*peak n := by
    change _ = 2*n.choose k
    rw [show 2*(k+1) = n+1 by omega,Nat.choose_succ_succ,
      Nat.choose_symm_of_eq_add (show n=k+1+k by omega),two_mul]
  have hw := even_peak (k+1)
  rw [he,show 2*(k+1)=n+1 by omega,Nat.cast_mul,Nat.cast_ofNat,pow_succ (2:ℝ) n] at hw
  rw [hc]
  linarith only [hw]

theorem lower_square (n : ℕ) :
    ((2:ℝ)^n)^2 ≤ 11/7 * (n+2) * (peak n:ℝ)^2 := by
  let k := (n+1)/2
  have hk : W k ≤ 11/7 := (W_le k).trans (by linarith [Real.pi_lt_d4])
  have he : 2*(k:ℝ)+1 ≤ n+2 := by exact_mod_cast (show 2*k+1 ≤ n+2 by unfold k; omega)
  rw [← peak_identity]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hk he (by positivity) (by norm_num)) (sq_nonneg _)

theorem upper_square (n : ℕ) :
    25/16 * (n:ℝ) * (peak n:ℝ)^2 ≤ ((2:ℝ)^n)^2 := by
  let k := (n+1)/2
  have he : (n:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show n ≤ 2*k by unfold k; omega)
  have hu : 25/16 * (n:ℝ) ≤ W k * (2*(k:ℝ)+1) := by
    calc
      _ ≤ Real.pi/2 * (2*(k:ℝ)) :=
        mul_le_mul (by linarith [Real.pi_gt_d2]) he (by positivity) (by positivity)
      _ ≤ ((2*(k:ℝ)+1)/(2*k+2)*(Real.pi/2)) * (2*k+1) := by
        field_simp
        linarith only [Real.pi_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_W k) (by positivity)
  rw [← peak_identity]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

end Ramsey.CellBands
