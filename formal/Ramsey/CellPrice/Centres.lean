module
public import Ramsey.CellPrice.Grid

/-! # Uniform exponent for the three kinds of centres -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellPrice
open CellDag

def leading (m w : ℕ) :=
  m + m/100 + rateCost m w + 98*w + 3*roots m + 1

theorem regular (m w : ℕ) :
    (2^m+1)*(grid m w 1+1) ≤ 2^(leading m w+overhead m w) := by
  apply charge (product (increment (le_rfl : 2^m ≤ (2:ℕ)^m)) (grid_bound m w 1))
  unfold leading
  omega

theorem ordinary (m w : ℕ) :
    (ordinaryCap m+1)*(grid m w 2+1) ≤ 2^(leading m w+overhead m w) := by
  have hu : ordinaryCap m ≤ 2^(2*roots m+roots m/100) := le_rfl
  apply charge (product (increment hu) (grid_bound m w 2))
  have h := rate_bound m w
  unfold leading
  omega

theorem rare_cost (m : ℕ) :
    (roots m + roots m/100 + 1) * roots m ≤ m + m/100 + roots m := by
  have hs : roots m * roots m ≤ m := Nat.sqrt_le _
  have hh : (roots m/100)*roots m ≤ m/100 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans hs
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

theorem rare (m w : ℕ) :
    (rareCap m+1)^roots m*(grid m w 1+1) ≤ 2^(leading m w+overhead m w) := by
  have hu : rareCap m ≤ 2^(roots m+roots m/100) := le_rfl
  apply charge (product (repeat_charge (increment hu) (roots m)) (grid_bound m w 1))
  have h := rare_cost m
  unfold leading
  omega

def cost (m w : ℕ) :=
  8*(roots m+1)+(10+8*roots m)+(leading m w+overhead m w+2)+1

theorem budget_charge (m w : ℕ) :
    budget m w + 1 ≤ 2^(cost m w) := by
  have h := three (regular m w) (ordinary m w) (rare m w)
  have hf := product (le_rfl : (2:ℕ)^(8*(roots m+1)) ≤ 2^(8*(roots m+1))) (tests_bound m)
  exact increment (product hf h)

end Ramsey.CellPrice
