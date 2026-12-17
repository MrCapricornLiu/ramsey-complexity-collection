module
public import Ramsey.CellTree.Assemble
public import Ramsey.CellRate.Result
public import Ramsey.CellBasis.Result

/-! # Decision trees below the local degree window -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellTree

theorem finite_result : FiniteGoal :=
  assemble CellBasis.result

theorem result : Goal :=
  limit CellRate.result finite_result

end Ramsey.CellTree
