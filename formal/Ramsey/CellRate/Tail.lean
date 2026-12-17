module
public import Ramsey.CellRate.Ratio

/-! # A lower tail bound from the missing middle band -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellRate
open CellTree

variable {m n t d h : ℕ}

/-- The first h omitted terms can be compared to the last h included
terms. Everything below them is already counted by the desired volume. -/
theorem band (hm : 0 < m) (hd : h ≤ d+1) (hi : m ≤ 8*(d+1-h+1))
    (hn : n ≤ 2*(d+1-h)+t+4) :
    (volume n (d+h) : ℝ) ≤ 2 * (volume n d:ℝ) * step m t^h := by
  let a := d+1-h
  have ha : a+h = d+1 := Nat.sub_add_cancel hd
  have hb : ∑ j ∈ range h, n.choose (a+j) ≤ volume n d := by
    unfold volume
    rw [← ha,sum_range_add]
    exact Nat.le_add_left _ _
  have hc : ∑ j ∈ range h, (n.choose (a+j) : ℝ) ≤ (volume n d:ℝ) := by exact_mod_cast hb
  have he : ∑ j ∈ range h, (n.choose (d+1+j) : ℝ) ≤
      (∑ j ∈ range h, (n.choose (a+j) : ℝ)) * step m t^h := by
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [show d+1+j = a+j+h by omega]
    exact shift hm (by unfold a; omega) (by unfold a; omega) h
  have hp : 1 ≤ step m t^h := one_le_pow₀ (step_one m t)
  rw [volume_add,Nat.cast_add,Nat.cast_sum]
  calc
    _ ≤ (volume n d:ℝ)*step m t^h + (volume n d:ℝ)*step m t^h :=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hp)
        (he.trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hp)))
    _ = _ := by ring

/-- A two-sided rounding of n around m/2 is allowed. In the small t
range at least one eighth of m lies below the shifted indices. -/
theorem tail (hm : 0 < m) (lo : m ≤ 2*n+1) (hi : 2*n ≤ m+1) (ht : 4*t+14 ≤ m)
    (hd : d = (m-t)/4) (hh : h = n/2-d) :
    (2:ℝ)^n ≤ 4 * (volume n d:ℝ) * step m t^h := by
  have he : d+h = n/2 := by omega
  have hu : (2:ℝ)^n ≤ 2 * (volume n (n/2):ℝ) := by exact_mod_cast lower_half n
  have hb := band (n:=n) (t:=t) (h:=h) (d:=d) hm (by omega) (by omega) (by omega)
  rw [he] at hb
  linarith only [hu,hb]

end Ramsey.CellRate
