module
public import Ramsey.CellDag.Single
public import Ramsey.CellRank.Result
public import Ramsey.CellBands.Result
public import Ramsey.CellCommon.Result

/-! # All vertex permutations on one event -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

theorem single_result : SingleGoal :=
  single CellRank.rank_bound CellRank.ratio CellBands.result

theorem rows_result : RowsGoal :=
  CellCommon.assemble single_result

end Ramsey.CellDag
