module
public import Ramsey.CoreMix.Result
public import Ramsey.CoreTree.Result

/-! # The limiting cost of a partitioning tree -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

theorem optimal : CoreTree.OptimalGoal := CoreTree.optimal minimum

end Ramsey.CoreMix
