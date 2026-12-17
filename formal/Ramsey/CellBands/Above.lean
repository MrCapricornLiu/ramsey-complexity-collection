module
public import Ramsey.CellBands.Roots

/-! # The two exceptional-row volume thresholds -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBands
open CellTree CellDag

variable {m d : ℕ}

/-- The larger reduction in width allows an 81 percent rate.
The argument tolerates a downward perturbation of the degree. -/
theorem near (hr : 65536 ≤ roots m) (lo : degree m ≤ d+4) (hi : d ≤ degree m) :
    81*2^(largeWidth m) ≤ 100*volume (largeWidth m) (d/2) := by
  have hm := room hr
  have hn := root_upper m
  unfold degree at lo hi
  let n := largeWidth m
  let h := d/2-n/2
  have hs : n/2+h=d/2 := by unfold h n largeWidth; omega
  change 81*2^n ≤ 100*volume n (d/2)
  rw [← hs]
  apply gain (r:=roots m) (a:=4499) (u:=4501) (b:=8648) (s:=31)
  · omega
  · exact width_fit hr (by unfold n largeWidth; omega)
  · unfold n largeWidth
    omega
  · unfold h n largeWidth
    omega
  · unfold h n largeWidth
    omega
  · decide
  decide

theorem rare (hr : 65536 ≤ roots m) (lo : degree m ≤ d+4) (hi : d ≤ degree m) :
    65*2^(tinyWidth m) ≤ 100*volume (tinyWidth m) (d/2) := by
  have hm := room hr
  have hn := root_upper m
  unfold degree at lo hi
  let n := tinyWidth m
  let h := d/2-n/2
  have hs : n/2+h=d/2 := by unfold h n tinyWidth; omega
  change 65*2^n ≤ 100*volume n (d/2)
  rw [← hs]
  apply gain (r:=roots m) (a:=1999) (u:=2001) (b:=9700) (s:=15)
  · omega
  · exact width_fit hr (by unfold n tinyWidth; omega)
  · unfold n tinyWidth
    omega
  · unfold h n tinyWidth
    omega
  · unfold h n tinyWidth
    omega
  · decide
  decide

end Ramsey.CellBands
