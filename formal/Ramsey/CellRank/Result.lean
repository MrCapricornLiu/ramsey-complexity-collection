module
public import Ramsey.CellRank.Downset
public import Ramsey.CellRank.Fractional
public import Ramsey.CellRank.Ratio

/-! # Rank estimates and fractional interpolation on a punctured cube -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellRank
open Parity CellTree CellBasis CellDag


theorem rank_profile {n : ℕ} (d : ℕ) (T : Finset (Vert n)) :
    profile d T.card ≤ rk d T := by
  rw [rk_standard,← card_standard T]
  exact lower_profile (standard_lower T) d

theorem rank_bound : RankGoal := by
  intro n d s T h
  rw [rk_standard,← card_standard T]
  exact lower_volume (standard_lower T) d (by rwa [card_standard])

end Ramsey.CellRank
