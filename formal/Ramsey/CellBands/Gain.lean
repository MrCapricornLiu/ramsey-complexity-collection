module
public import Ramsey.CellBands.Window

/-! # From a central interval to a lower bound on the volume -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBands
open CellTree CellDag

variable {n r h u a b s : ℕ}

/-- The width h+1 is bounded by u/10000 times the ambient square
root r. The cubic correction then discards at most (10000-b)/10000
of the h copies of the peak. -/
theorem loss (hn : 9999*r^2 ≤ 10000*n) (hu : 10000*(h+1) ≤ u*r)
    (hnum : 2*u^2 + 3*b*9999 ≤ 3*10000*9999) :
    10000*(h+1)*(2*h+1) + 3*b*n ≤ 3*10000*n := by
  have hb : b ≤ 10000 := by omega
  have hl : 2*u^2 ≤ 3*(10000-b)*9999 := by omega
  have ht : 2*10000*(h+1)^2 ≤ 3*(10000-b)*n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10000)
    linarith only [Nat.pow_le_pow_left hu 2,Nat.mul_le_mul_right (r^2) hl,
      Nat.mul_le_mul_left (3*(10000-b)) hn]
  have he : (10000-b+b)*n = 10000*n := by rw [Nat.sub_add_cancel hb]
  linarith only [ht,he,Nat.zero_le h]

theorem retained (hn : 0 < n)
    (hl : 10000*(h+1)*(2*h+1) + 3*b*n ≤ 3*10000*n) :
    10000*volume n (n/2) + b*h*peak n ≤ 10000*volume n (n/2+h) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*n by positivity)
  linarith only [Nat.mul_le_mul_right (h*peak n) hl, window n h]

theorem excess (ha : a*r ≤ 10000*h) (hc : 797*2^n ≤ 1000*r*peak n)
    (hnum : 1000000000*s ≤ b*a*797) :
    100*s*2^n ≤ b*h*peak n := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10000000)
  linarith only [Nat.mul_le_mul_right (2^n) hnum,Nat.mul_le_mul_left (b*a) hc,
    Nat.mul_le_mul_left (b*peak n) ha]

theorem gain (hr : 10000 ≤ r) (hn : 9999*r^2 ≤ 10000*n) (hn' : n ≤ r^2+2*r)
    (ha : a*r ≤ 10000*h) (hu : 10000*(h+1) ≤ u*r)
    (hu' : 2*u^2+3*b*9999 ≤ 3*10000*9999) (ha' : 1000000000*s ≤ b*a*797) :
    (50+s)*2^n ≤ 100*volume n (n/2+h) := by
  have hpos : 0 < n := by
    have := Nat.pow_le_pow_left hr 2
    omega
  have hl := retained hpos (loss hn hu hu')
  have he := excess ha (peak_lower hr hn') ha'
  linarith only [hl,he,lower_half n]

end Ramsey.CellBands
