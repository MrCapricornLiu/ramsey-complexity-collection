module
public import Ramsey.CellDag.Complete
public import Ramsey.CellDag.TypicalRows
public import Ramsey.CellLens.Result
public import Ramsey.CellTerminal.Result
public import Ramsey.CellSelect.Result
public import Ramsey.CellBatch.Result
public import Ramsey.CellPrice.Result
public import Ramsey.CellCover.Result

/-! # Near-minimum semantic DAGs below the pairwise degree window -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

theorem result : Goal :=
  assembled CellTerminal.result CellSelect.result CellLens.result CellBatch.result
    rows_result CellBands.result CellCover.result CellPrice.result

end Ramsey.CellDag
