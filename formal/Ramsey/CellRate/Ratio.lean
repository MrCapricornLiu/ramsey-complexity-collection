module
public import Ramsey.CellRate.Half

/-! # Uniform comparison of adjacent binomial coefficients near the centre -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellRate
open CellTree

variable {m n t i : ℕ}

/-- An upper bound on the cost of advancing one index. -/
def step (m t : ℕ) : ℝ := Real.exp (((8*(t+4) : ℕ) : ℝ) / m)

theorem step_one (m t : ℕ) : 1 ≤ step m t := by
  apply Real.one_le_exp
  positivity

theorem step_power (hm : 0 < m) (t : ℕ) :
    step m t ^ m ≤ (2:ℝ)^(16*(t+4)) := by
  let a := 8*(t+4)
  have h : Real.exp 1 ≤ (2:ℝ)^2 := by linarith [Real.exp_one_lt_d9]
  change Real.exp ((a:ℝ)/m)^m ≤ _
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  calc
    _ = Real.exp 1 ^ a := by rw [← Real.exp_nat_mul,mul_one]
    _ ≤ ((2:ℝ)^2)^a := pow_le_pow_left₀ (Real.exp_pos _).le h _
    _ = _ := by rw [← pow_mul,show 2*a=16*(t+4) by unfold a; omega]

theorem ratio (hm : 0 < m) (hi : m ≤ 8*(i+1)) (hn : n ≤ 2*i+t+4) :
    ((n-i:ℕ):ℝ) ≤ ((i+1:ℕ):ℝ) * step m t := by
  let a := 8*(t+4)
  have he : (n-i)*m ≤ (i+1)*(a+m) := by
    calc
      _ ≤ ((i+1)+(t+4))*m := Nat.mul_le_mul_right _ (by omega)
      _ = (i+1)*m+(t+4)*m := Nat.add_mul _ _ _
      _ ≤ (i+1)*m+(t+4)*(8*(i+1)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
      _ = _ := by unfold a; ring
  have hh : ((n-i:ℕ):ℝ) * m ≤ ((i+1:ℕ):ℝ) * (a+(m:ℝ)) := by exact_mod_cast he
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((a:ℝ)/m)) (Nat.cast_nonneg _))
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < m)).mp
  rwa [mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),one_mul]

theorem advance (hm : 0 < m) (hi : m ≤ 8*(i+1)) (hn : n ≤ 2*i+t+4) :
    (n.choose (i+1) : ℝ) ≤ n.choose i * step m t := by
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr (Nat.succ_pos i) : (0:ℝ) < ((i+1:ℕ):ℝ))).mp
  rw [← Nat.cast_mul,Nat.choose_succ_right_eq,Nat.cast_mul,mul_assoc,mul_comm (step m t)]
  exact mul_le_mul_of_nonneg_left (ratio hm hi hn) (Nat.cast_nonneg _)

theorem shift (hm : 0 < m) (hi : m ≤ 8*(i+1)) (hn : n ≤ 2*i+t+4) (h : ℕ) :
    (n.choose (i+h) : ℝ) ≤ n.choose i * step m t ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc,pow_succ,← mul_assoc]
    apply le_trans (advance (m:=m) (t:=t) hm (by omega) (by omega))
    exact mul_le_mul_of_nonneg_right ih (le_trans zero_le_one (step_one m t))

end Ramsey.CellRate
