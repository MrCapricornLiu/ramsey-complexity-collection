module
public import Ramsey.CellRate.Pieces

/-! # A uniform bound for the product of both block counts -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellRate
open CellTree

variable {m t : ℕ}

theorem small (hm : 32 ≤ m) (ht : 4*t+14 ≤ m) :
    cells m t ^ (3*m) ≤ 2^(48*(m+t^2)) := by
  have ha := pieces_power (n:=m/2) hm (by omega) (by omega) ht
  have hb := pieces_power (n:=m-m/2) hm (by omega) (by omega) ht
  rw [cells,mul_comm 3 m,pow_mul,mul_pow]
  calc
    _ ≤ (2^(8*(m+t^2)) * 2^(8*(m+t^2)))^3 := Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) _
    _ = 2^(48*(m+t^2)) := by
      rw [← pow_add,← pow_mul]
      congr 1
      ring

theorem cells_le (m t : ℕ) : cells m t ≤ 2^m := by
  unfold cells
  apply le_trans (Nat.mul_le_mul (pieces_le _ _) (pieces_le _ _))
  rw [← pow_add,Nat.add_sub_of_le (Nat.div_le_self _ _)]

theorem large (hm : 32 ≤ m) (ht : m < 4*t+14) :
    cells m t ^ (3*m) ≤ 2^(96*(m+t^2)) := by
  have hs : (4*t+14)^2 ≤ 32*t^2+392 := by
    have hh : (4*(t:ℤ)+14)^2 ≤ 32*(t:ℤ)^2+392 := by nlinarith [sq_nonneg (4*(t:ℤ)-14)]
    exact_mod_cast hh
  have he := (Nat.pow_le_pow_left ht.le 2).trans hs
  apply le_trans (Nat.pow_le_pow_left (cells_le m t) _)
  rw [← pow_mul,show m*(3*m) = 3*m^2 by ring]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The estimate holds for every natural t, even if the subtraction
in the interpolation order has already saturated at zero. -/
theorem estimate (m t : ℕ) (hm : 32 ≤ m) :
    cells m t ^ (3*m) ≤ 2^(96*(m+t^2)) := by
  rcases le_or_gt (4*t+14) m with ht|ht
  · exact (small hm ht).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact large hm ht

theorem result : Ramsey.CellTree.VolumeGoal := by
  refine ⟨96,?_⟩
  filter_upwards [eventually_ge_atTop 32] with m hm
  exact fun t _ => estimate m t hm

end Ramsey.CellRate
