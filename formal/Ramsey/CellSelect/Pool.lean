module
public import Ramsey.CellDag.SelectGoal
public import Ramsey.CellRank.Result

/-! # Density for both single centres and full tuples -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellSelect
open BinaryRamsey CellTree CellDag

variable {m : ℕ} {g : RG m}

theorem pool_single (g : RG m) (c : Bool) (i : Position m) (z : Vert m) :
    pool g c {i} (fun _ => z) = neighbours g c z := by
  ext u
  simp [pool,common]

/-- A repeated name makes the pool empty. Otherwise a common neighbourhood
of the full tuple is small enough for the rank lower bound. -/
theorem pool_full (hv : Volumes m) (hg : RowsOk g) (c : Bool)
    {R : Finset (Position m)} (hr : R.card = roots m) (v : Position m → Vert m) :
    Density (CellDag.half m) 81 100 (pool g c R v) := by
  have hc : (pool g c R v).card ≤ 2^(largeWidth m) := by
    unfold pool
    split
    · exact hg.common c _ (by omega)
    · simp
  intro T ht
  have hd := (card_le_card ht).trans hc
  have hk := CellRank.rank_bound m (CellDag.half m) (largeWidth m) T hd
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(largeWidth m))
  calc
    _ = 81 * 2^(largeWidth m) * T.card := by ac_rfl
    _ ≤ 100 * CellTree.volume (largeWidth m) (CellDag.half m) * T.card :=
      Nat.mul_le_mul_right _ hv.near
    _ = 100 * (CellTree.volume (largeWidth m) (CellDag.half m) * T.card) := Nat.mul_assoc _ _ _
    _ ≤ 100 * (2^(largeWidth m) * rk (CellDag.half m) T) := Nat.mul_le_mul_left _ hk
    _ = _ := by ac_rfl

end Ramsey.CellSelect
