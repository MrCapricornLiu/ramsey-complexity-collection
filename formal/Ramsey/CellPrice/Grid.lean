module
public import Ramsey.CellPrice.Powers

/-! # Cost of a grid and its segment choices -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellPrice
open CellDag

/-- Contribution from the number of independent segment choices at p=1. -/
def rateCost (m w : ℕ) := 98*w*segments m w

/-- Polynomial testing overhead together with the constant lookup cost. -/
def overhead (m w : ℕ) := 12+8*roots m+10002*(300*w+1)

theorem lookup (m w : ℕ) :
    tests m + segments m w * nodes w ≤ 2^(11+8*roots m+10002*(300*w+1)) := by
  have hs : segments m w ≤ 2^(2*roots m) :=
    (Nat.succ_le_succ (Nat.div_le_self _ _)).trans (root_factor m)
  have hn : nodes w ≤ 2^(10002*(300*w+1)) := le_rfl
  have he : 11+8*roots m+10002*(300*w+1) =
      (10+8*roots m+10002*(300*w+1))+1 := by omega
  rw [he]
  exact together (charge (tests_bound m) (by omega)) (charge (product hs hn) (by omega))

theorem grid_bound (m w p : ℕ) :
    grid m w p + 1 ≤ 2^(rateCost m w*p+overhead m w) := by
  have hc : choices w p ^ segments m w ≤ 2^(rateCost m w*p) := by
    rw [rateCost,mul_right_comm (98*w) (segments m w),pow_mul]
    exact le_rfl
  apply charge (increment (product hc (lookup m w)))
  unfold overhead
  omega

theorem rate_bound (m w : ℕ) :
    100*rateCost m w ≤ 98*m + 9800*w := by
  have h := Nat.mul_div_le m (100*w)
  unfold rateCost segments
  linarith only [h]

end Ramsey.CellPrice
