module
public import Ramsey.CellDag.Price

/-! # Elementary rules for charging node counts in the exponent -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellPrice
open CellDag

variable {a b x y z : ℕ}

theorem charge (hx : x ≤ 2^a) (h : a ≤ b) : x ≤ 2^b :=
  hx.trans (Nat.pow_le_pow_right (by decide) h)

theorem product (hx : x ≤ 2^a) (hy : y ≤ 2^b) : x*y ≤ 2^(a+b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem together (hx : x ≤ 2^a) (hy : y ≤ 2^a) : x+y ≤ 2^(a+1) := by
  rw [pow_succ,Nat.mul_two]
  exact Nat.add_le_add hx hy

theorem increment (hx : x ≤ 2^a) : x+1 ≤ 2^(a+1) :=
  together hx (Nat.two_pow_pos _)

theorem three (hx : x ≤ 2^a) (hy : y ≤ 2^a) (hz : z ≤ 2^a) :
    x+y+z ≤ 2^(a+2) :=
  together (together hx hy) (charge hz (Nat.le_succ _))

theorem repeat_charge (hx : x ≤ 2^a) (t : ℕ) : x^t ≤ 2^(a*t) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx t

theorem root_factor (m : ℕ) : m+1 ≤ 2^(2*roots m) := by
  have h : m+1 ≤ (roots m + 1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have hp : roots m + 1 ≤ 2^roots m := Nat.lt_two_pow_self
  exact h.trans ((repeat_charge hp 2).trans_eq (by rw [Nat.mul_comm (roots m) 2]))

theorem tests_bound (m : ℕ) : tests m ≤ 2^(10+8*roots m) := by
  have h : (m+1)^4 ≤ 2^(8*roots m) := by
    rw [show 8*roots m = (2*roots m)*4 by ring]
    exact repeat_charge (root_factor m) 4
  exact product (by decide : 1024 ≤ 2^10) h

end Ramsey.CellPrice
