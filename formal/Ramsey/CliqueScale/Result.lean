module
public import Ramsey.CliqueScale.Three
public import Ramsey.CliqueScale.Packing
public import Ramsey.CliqueLift.Result
public import Ramsey.CliqueCover.Result

/-! # Bounds for four and six with all large palettes -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueScale

theorem result : Goal :=
  combine ⟨packing, CliqueCover.result, CliqueLift.result⟩

end Ramsey.CliqueScale
