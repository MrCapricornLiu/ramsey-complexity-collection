module
public import Ramsey.Triangular.Assemble
public import Ramsey.LayerRank.Result
public import Ramsey.ColourLoad.Result
public import Ramsey.Exposure.Result

/-! # The diagonal bound, uniformly in the number of colours -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

theorem result : Goal := assemble LayerRank.result Exposure.result ColourLoad.result

end Ramsey.Triangular
