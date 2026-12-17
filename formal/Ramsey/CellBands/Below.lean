module
public import Ramsey.CellBands.Above

/-! # Bounds for degree offsets below the middle and near the endpoint -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBands
open CellTree CellDag

variable {r n m d a b : ℕ}

/-- Only the difference from the middle on each side is lost in
comparing the two volumes. -/
theorem ratio_bound (hc : 5*r*peak n ≤ 4*2^n) (hl : 1000*(n/2-a) ≤ 51*r)
    (hh : 1000*(b-n/2) ≤ r) :
    91*volume n b ≤ 100*volume n a := by
  linarith only [interval n a (n/2),interval n (n/2) b,lower_half n,hc,
    Nat.mul_le_mul_right (peak n) hl,Nat.mul_le_mul_right (peak n) hh,Nat.zero_le (2^n)]

theorem thirds (hc : 5*r*peak n ≤ 4*2^n) (hl : 8*(n/2-a) ≤ r) :
    2^n ≤ 3*volume n a := by
  linarith only [interval n a (n/2),lower_half n,hc,
    Nat.mul_le_mul_right (peak n) hl,Nat.zero_le (2^n)]

theorem offset (m l : ℕ) : rows m + l + 1 - m/2 ≤ l+4 := by
  unfold rows
  omega

theorem ratio (hm : 2^32 ≤ m) (lo : degree m ≤ d+4) :
    91*volume m (high m) ≤ 100*volume m (d/2) := by
  apply ratio_bound (peak_upper (root_lower m))
  · have hr := root_large hm
    have hu := room hr
    unfold degree at lo
    omega
  exact (Nat.mul_le_mul_left 1000 (offset m _)).trans (high_log hm)

theorem unary (hr : 65536 ≤ roots m) (lo : degree m ≤ d+4) (hi : d ≤ degree m) :
    99*2^m ≤ 100*volume m (d-1) := by
  have hu := room hr
  unfold degree at lo hi
  exact endpoint (by omega) (by omega)

theorem pairs (hr : 65536 ≤ roots m) (lo : degree m ≤ d+4) :
    2^(2*m) ≤ 3*volume (2*m) (d-2) := by
  have hc : roots m ^ 2 ≤ 2*m := (root_lower m).trans (by omega)
  have hu := room hr
  unfold degree at lo
  exact thirds (peak_upper hc) (by omega)

end Ramsey.CellBands
