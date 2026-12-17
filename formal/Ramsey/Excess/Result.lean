module
public import Ramsey.Excess.Assemble
public import Ramsey.Excess.PatternGoal
public import Ramsey.Signed.Question

/-! # From unconditional detection to the strict cost for every labelling -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Excess

theorem pattern : PatternGoal := Signed.independence

theorem result : Goal := assemble Signed.tests

end Ramsey.Excess
