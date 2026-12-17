module
public import Ramsey.CellPrice.Centres

/-! # A uniform exponential saving on the auxiliary budget -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellPrice
open CellDag

variable {m w : ℕ}

theorem cost_upper (m w : ℕ) :
    100*cost m w ≤ 199*m + 100*(27*roots m + 3000796*w + 10036) := by
  have h := rate_bound m w
  unfold cost leading overhead
  omega

/-- Before absorbing the lower-order terms, the leading exponent
is 1.99 times m, for every pair of natural parameters. -/
theorem envelope (m w : ℕ) :
    budget m w + 1 ≤ 2^(199*m/100 + 27*roots m + 3000796*w + 10036) := by
  apply charge (budget_charge m w)
  have h := cost_upper m w
  omega

/-- An explicit threshold, with at least floor(m/200) bits left over. -/
theorem estimate (hm : (100000*(w+1))^2 ≤ m) :
    budget m w + 1 ≤ 2^(2*m-m/200) := by
  have hr : 100000*(w+1) ≤ roots m := Nat.le_sqrt.mpr (by rw [← sq]; exact hm)
  have hs : 100000 * roots m ≤ m :=
    (Nat.mul_le_mul_right _ (show 100000 ≤ roots m by omega)).trans (Nat.sqrt_le m)
  apply charge (envelope m w)
  omega

theorem result : Ramsey.CellDag.PriceGoal := by
  intro w _
  filter_upwards [eventually_ge_atTop ((100000*(w+1))^2)] with m hm
  rw [← pow_mul,mul_comm m 2]
  exact charge (estimate hm) (Nat.sub_le _ _)

end Ramsey.CellPrice
