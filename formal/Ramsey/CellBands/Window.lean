module
public import Ramsey.CellBands.Peak

/-! # A quadratic loss bound above the middle layer -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBands
open CellTree CellDag

/-- The loss in a single step, in units of the peak coefficient.
The statement allows indices even beyond the end of the row. -/
theorem adjacent (n j : ℕ) :
    n * n.choose (n/2+j) ≤ n * n.choose (n/2+j+1) + (4*j+2)*peak n := by
  let k := n/2+j
  have hk : n ≤ 2*(k+1) := by unfold k; omega
  have hl : k+1 ≤ (n-k)+(2*j+1) := by unfold k; omega
  have hc : n.choose k ≤ peak n := Nat.choose_le_middle _ _
  have hu : n.choose k * (k+1) ≤ n.choose (k+1) * (k+1) + peak n*(2*j+1) := by
    apply (Nat.mul_le_mul_left (n.choose k) hl).trans
    rw [Nat.mul_add,Nat.choose_succ_right_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  change n * n.choose k * (k+1) ≤ (n * n.choose (k+1) + (4*j+2)*peak n) * (k+1)
  nlinarith only [Nat.mul_le_mul_left n hu,Nat.mul_le_mul_right (peak n*(2*j+1)) hk]

theorem quadratic (n j : ℕ) :
    n*peak n ≤ n*n.choose (n/2+j) + 2*j^2*peak n := by
  induction j with
  | zero => simp [peak]
  | succ j ih =>
    rw [← Nat.add_assoc]
    nlinarith only [ih,adjacent n j]

/-- Sum the estimates for the h layers beyond the middle, keeping
the exact cubic correction. -/
theorem window (n h : ℕ) :
    3*n*(volume n (n/2) + h*peak n) ≤
      3*n*volume n (n/2+h) + h*(h+1)*(2*h+1)*peak n := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc,volume_succ]
    have hu := quadratic n (h+1)
    rw [← Nat.add_assoc] at hu
    nlinarith only [ih,hu]

end Ramsey.CellBands
