module
public import Ramsey.TreeUpper.Count

/-! # Numerical bound for the prefix and classification stages -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.TreeUpper
open Palette Palette.Maximum TreeProfile BinaryRamsey.Branch
open BinaryRamsey (Vertex Position)

variable {m d L : ℕ}

theorem palette_scale (hm : 8 ≤ m) : 8*2^partBits m ≤ m ∧ m < 16*2^partBits m := by
  have hlo := Nat.pow_log_le_self 2 (show m/8 ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m/8)
  rw [pow_succ] at hhi
  unfold partBits
  omega

theorem row_scale (hm : m < 16*2^d) (hl : L ≤ 2^d) : 1+m*L ≤ 2^(2*d+4) := by
  have h : m*L < (16*2^d)*2^d :=
    lt_of_le_of_lt (Nat.mul_le_mul_left m hl) (Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _))
  rw [two_mul,pow_add,pow_add]
  rw [show 2^d * 2^d * 2^4 = 16*2^d*2^d by ring]
  omega

/-- Even after converting leaves to nodes, the exponent fits within
four times the requested scale. -/
theorem node_scale (hlo : 8*2^d ≤ m) (hhi : m < 16*2^d) (hl : L ≤ 2^d) :
    2*(2^(2*2^d + d*(L+1)) * terminal m L) ≤ 2^(4*(m+L*(d+1))) := by
  have hd : d < 2^d := Nat.lt_two_pow_self
  have he : (2*2^d + d*(L+1)) + ((2*d+4)*(L+2)+2*m) + 1 ≤ 4*(m+L*(d+1)) := by
    ring_nf
    omega
  unfold terminal
  calc
    _ ≤ 2*(2^(2*2^d + d*(L+1)) * ((2^(2*d+4))^(L+2)*2^(2*m))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (row_scale hhi hl) _)
    _ = 2^((2*2^d + d*(L+1)) + ((2*d+4)*(L+2)+2*m) + 1) := by
      rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,pow_succ' (2:ℕ) (_ + _)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

end Ramsey.TreeUpper
