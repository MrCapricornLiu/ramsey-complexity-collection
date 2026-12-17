module
public import Ramsey.CellDag.Price

/-! # Bounding the costs of the two stages of centre selection -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace Ramsey.CellSelect
open CellDag

def reserve (m w : ℕ) :=
  (2^m+1) * (grid m w 1+1) +
    (ordinaryCap m+1) * (grid m w 2+1) +
    (rareCap m+1) ^ roots m * (grid m w 1+1)

def enumerateCost (m w r : ℕ) :=
  (4*(rareCap m+1))^r * (grid m w 1+1)

def scanCost (m w r : ℕ) :=
  2^(4*r + 2*(roots m+1)) * reserve m w

theorem reserve_pos (m w : ℕ) : 0 < reserve m w := by
  unfold reserve
  positivity

theorem scan_pos (m w r : ℕ) : 0 < scanCost m w r := by
  unfold scanCost
  exact Nat.mul_pos (by positivity) (reserve_pos m w)

theorem enumerate_start (m w : ℕ) : grid m w 1 ≤ enumerateCost m w 0 := by
  simp [enumerateCost]

theorem enumerate_step (m w r : ℕ) :
    2*rareCap m*(enumerateCost m w r + 1)+1 ≤ enumerateCost m w (r+1) := by
  have h : 0 < enumerateCost m w r := by unfold enumerateCost; positivity
  have he : enumerateCost m w (r+1) = 4*(rareCap m+1)*enumerateCost m w r := by
    unfold enumerateCost
    rw [pow_succ']
    exact Nat.mul_assoc _ _ _
  rw [he]
  nlinarith [Nat.mul_le_mul_left (rareCap m) h]

theorem enumerate_le_scan (m w : ℕ) :
    enumerateCost m w (roots m) ≤ scanCost m w 0 := by
  unfold enumerateCost scanCost
  rw [mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul (by
    rw [show 4 = (2:ℕ)^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.le_add_left _ _)

theorem singleton_cost {m w : ℕ} (r a b : ℕ) (h : (a+1)*(b+1) ≤ reserve m w) :
    2*a*(b+1)+1 ≤ scanCost m w r := by
  calc
    _ ≤ 2*((a+1)*(b+1)) := by nlinarith
    _ ≤ 2^(4*r + 2*(roots m+1)) * reserve m w :=
      Nat.mul_le_mul (Nat.le_self_pow (by omega) _) h

theorem normal_cost (m w r : ℕ) :
    2*2^m*(grid m w 1+1)+1 ≤ scanCost m w r := by
  exact singleton_cost _ _ _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem medium_cost (m w r : ℕ) :
    2*ordinaryCap m*(grid m w 2+1)+1 ≤ scanCost m w r := by
  exact singleton_cost _ _ _ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem scan_step (m w r : ℕ) :
    2*3*(scanCost m w r+1)+1 ≤ scanCost m w (r+1) := by
  have h := scan_pos m w r
  have he : scanCost m w (r+1) = 16*scanCost m w r := by
    unfold scanCost
    rw [show 4*(r+1)+2*(roots m+1) = 4+(4*r+2*(roots m+1)) by omega,
      pow_add,Nat.mul_assoc]
    rfl
  rw [he]
  omega

theorem finish_cost (m w : ℕ) :
    scanCost m w (roots m) + scanCost m w (roots m) + 1 ≤ budget m w := by
  have hp := scan_pos m w (roots m)
  calc
    _ ≤ 4 * scanCost m w (roots m) := by omega
    _ = 2^(2+(4*roots m+2*(roots m+1))) * reserve m w := by
      unfold scanCost
      rw [pow_add (2:ℕ) 2,Nat.mul_assoc (2^2)]
      rfl
    _ ≤ 2^(8*(roots m+1)) * tests m * reserve m w := by
      refine Nat.mul_le_mul_right _ ?_
      refine (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
        2+(4*roots m+2*(roots m+1)) ≤ 8*(roots m+1))).trans ?_
      exact Nat.le_mul_of_pos_right _ (by unfold tests; positivity)

end Ramsey.CellSelect
