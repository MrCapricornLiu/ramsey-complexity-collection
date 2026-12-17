module
public import Ramsey.Prune.Goal

/-! # A generating-function estimate with integer exponents -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneScale
open Prune

variable {m L y d M : ℕ}

/-- Discounting degree j by z^j bounds any truncated binomial sum.
There is no restriction d ≤ M. -/
theorem tilted_sum (M d : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z^d * (∑ j ∈ range (d+1), (M.choose j : ℝ)) ≤ (z+1)^M := by
  let a := fun j => z^j * (M.choose j : ℝ)
  have hsub : ∑ j ∈ range (d+1), a j ≤ ∑ j ∈ range (M+1), a j := by
    rcases le_total d M with h|h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun j _ _ => mul_nonneg (pow_nonneg hz _) (Nat.cast_nonneg _)
    · exact le_of_eq (sum_subset (range_mono (by omega)) (by
        intro i _ hi
        have hi' : M < i := by rw [mem_range] at hi; omega
        simp [a,Nat.choose_eq_zero_of_lt hi'])).symm
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (d+1), a j := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hz hz' (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
    _ ≤ _ := hsub
    _ = _ := by simp [add_pow,a]

theorem tilted_entropy {u : ℕ} (hy : 0 < y) (h : M ≤ 3*u*y) :
    ((y:ℝ)⁻¹ + 1)^M ≤ 2^(5*u) := by
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  have hm : (M:ℝ) * (y:ℝ)⁻¹ ≤ (3*u:ℕ) * (1:ℝ) := by
    rw [← div_eq_mul_inv,mul_one,div_le_iff₀ hy']
    exact_mod_cast h
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ (Real.exp ((y:ℝ)⁻¹))^M :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ ≤ (Real.exp 1)^(3*u) := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr hm
    _ ≤ 3^(3*u) := pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ ≤ _ := by
      rw [pow_mul,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem entropy_bound {u : ℕ} (hy : 0 < y) (h : M ≤ 3*u*y) (d : ℕ) :
    (∑ j ∈ range (d+1), M.choose j) ≤ 2^(d * Nat.clog 2 y + 5*u) := by
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast hy
  have htilt := tilted_sum M d (z:=(y:ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ hy')
  have he := htilt.trans (tilted_entropy hy h)
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)] at he
  have h' : (∑ j ∈ range (d+1), M.choose j) ≤ y^d * 2^(5*u) := by exact_mod_cast he
  rw [pow_add,mul_comm d,pow_mul]
  exact h'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))

/-- The degree coefficient is rounded up only once, after multiplication. -/
def bits (m L : ℕ) := Nat.clog 2 (m*L)

def entropy (m L d : ℕ) := d * bits m L + 5*(m/L+1)

theorem monomials_bound (hm : 0 < m) (hL : 0 < L) (d : ℕ) :
    monomials m d ≤ 2^(entropy m L d) := by
  have h : 3*m*m + 1 ≤ 3*(m/L+1)*(m*L) := by
    have h₀ := Nat.lt_mul_div_succ m hL
    have h₁ := Nat.mul_le_mul_left (3*m) (show m+1 ≤ L*(m/L+1) from h₀)
    nlinarith
  exact entropy_bound (by positivity) h d

theorem bits_le (m : ℕ) {L : ℕ} (h : L = Nat.log 2 m) :
    bits m L ≤ L + Nat.log 2 L + 2 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [show L + Nat.log 2 L + 2 = (L+1) + (Nat.log 2 L+1) by omega,pow_add]
  exact Nat.mul_le_mul (by rw [h]; exact (Nat.lt_pow_succ_log_self (by decide) _).le)
    (Nat.lt_pow_succ_log_self (by decide) _).le

end Ramsey.PruneScale
