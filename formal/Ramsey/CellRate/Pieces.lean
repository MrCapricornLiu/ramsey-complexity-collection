module
public import Ramsey.CellRate.Tail

/-! # Rounding the volume quotient and raising it to the m-th power -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellRate
open CellTree

variable {m n t d h : ℕ}

theorem pieces_small (hm : 0 < m) (lo : m ≤ 2*n+1) (hi : 2*n ≤ m+1)
    (ht : 4*t+14 ≤ m) (hd : d = (m-t)/4) (hh : h = n/2-d) :
    (pieces n d:ℝ) ≤ 8 * step m t^h := by
  have hv : (0:ℝ) < volume n d := Nat.cast_pos.mpr (volume_pos _ _)
  have hr : (pieces n d:ℝ) * volume n d ≤ 2^n + (volume n d:ℝ) := by
    exact_mod_cast rounding n d
  have hp : 1 ≤ step m t^h := one_le_pow₀ (step_one m t)
  have hmul := le_mul_of_one_le_right hv.le hp
  apply (mul_le_mul_iff_left₀ hv).mp
  linarith only [hr,tail hm lo hi ht hd hh,hmul,hv]

theorem cost_exp (hm : 32 ≤ m) (hh : 4*h ≤ t+4) :
    3*m + 16*(t+4)*h ≤ 8*(m+t^2) := by
  have hs : (t+4)^2 ≤ 2*t^2+32 := by
    have hu : ((t:ℤ)+4)^2 ≤ 2*(t:ℤ)^2+32 := by nlinarith [sq_nonneg ((t:ℤ)-4)]
    exact_mod_cast hu
  have hv : 16*(t+4)*h ≤ 4*(t+4)^2 := by
    nlinarith only [Nat.mul_le_mul_left (4*(t+4)) hh]
  omega

theorem pieces_power (hm : 32 ≤ m) (lo : m ≤ 2*n+1) (hi : 2*n ≤ m+1)
    (ht : 4*t+14 ≤ m) :
    pieces n ((m-t)/4)^m ≤ 2^(8*(m+t^2)) := by
  let d := (m-t)/4
  let h := n/2-d
  have hm' : 0 < m := by omega
  have hb : (pieces n d:ℝ) ≤ 8 * step m t^h := pieces_small hm' lo hi ht rfl rfl
  have hs : 0 ≤ step m t := zero_le_one.trans (step_one _ _)
  have hh : 4*h ≤ t+4 := by unfold h d; omega
  have he : (pieces n d:ℝ)^m ≤ (2:ℝ)^(8*(m+t^2)) := by
    calc
      _ ≤ (8 * step m t^h)^m := pow_le_pow_left₀ (by positivity) hb _
      _ = 2^(3*m) * (step m t^m)^h := by
        rw [mul_pow,pow_mul (2:ℝ),← pow_mul (step m t),← pow_mul (step m t),mul_comm h m]
        norm_num
      _ ≤ 2^(3*m) * ((2:ℝ)^(16*(t+4)))^h :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (step_power hm' _) _) (by positivity)
      _ = 2^(3*m + 16*(t+4)*h) := by rw [pow_add,pow_mul (2:ℝ) (16*(t+4)) h]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (cost_exp hm hh)
  exact_mod_cast he

end Ramsey.CellRate
