module
public import Ramsey.CellBands.Below

/-! # All five volume bounds with an explicit threshold and rounding margin -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBands
open CellTree CellDag

variable {m d : ℕ}

/-- The cutoff using the floor of the real expression differs from
the degree used by Volumes by at most one downward step. -/
theorem floor_margin (m : ℕ) :
    degree m ≤ ⌊(m:ℝ) - Real.sqrt m / 10⌋₊ + 1 := by
  let f := ⌊(m:ℝ) - Real.sqrt m / 10⌋₊
  let t := roots m / 10
  have hr : Real.sqrt m < (roots m:ℝ)+1 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    have hs : m < (roots m+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
    exact_mod_cast hs
  have ht : (roots m:ℝ)+1 ≤ 10*((t:ℝ)+1) := by
    exact_mod_cast (show roots m + 1 ≤ 10*(t+1) by unfold t; omega)
  have hf : (m:ℝ) - Real.sqrt m / 10 < (f:ℝ)+1 := Nat.lt_floor_add_one _
  have he : (m:ℝ) < (f:ℝ)+t+2 := by linarith only [hr,ht,hf]
  have h : m < f+t+2 := by exact_mod_cast he
  change m-t ≤ f+1
  omega

/-- All five bounds hold for any d at least the specified degree minus
four. This allows either direction of rounding the real-valued cutoff. -/
theorem thresholds (hm : 2^32 ≤ m) (hd : degree m ≤ d+4) :
    81*2^(largeWidth m) ≤ 100*volume (largeWidth m) (d/2) ∧
    65*2^(tinyWidth m) ≤ 100*volume (tinyWidth m) (d/2) ∧
    91*volume m (high m) ≤ 100*volume m (d/2) ∧
    99*2^m ≤ 100*volume m (d-1) ∧
    2^(2*m) ≤ 3*volume (2*m) (d-2) := by
  have hr := root_large hm
  let e := min d (degree m)
  have he : e ≤ d := min_le_left _ _
  have hi : e ≤ degree m := min_le_right _ _
  have lo : degree m ≤ e+4 := by unfold e; omega
  have hv : e/2 ≤ d/2 := by omega
  exact ⟨(near hr lo hi).trans (Nat.mul_le_mul_left _ (volume_mono _ hv)),
    (rare hr lo hi).trans (Nat.mul_le_mul_left _ (volume_mono _ hv)),
    ratio hm hd,
    (unary hr lo hi).trans (Nat.mul_le_mul_left _ (volume_mono _ (by omega))),
    pairs hr hd⟩

theorem at_size (hm : 2^32 ≤ m) : Volumes m := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := thresholds hm (Nat.le_add_right (degree m) 4)
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem result : Ramsey.CellDag.BandsGoal := by
  filter_upwards [eventually_ge_atTop (2^32)] with m hm
  exact at_size hm

end Ramsey.CellBands
