module
public import Ramsey.CoreRates.ChooseFront
public import Ramsey.CoreCountScale.Count
public import Ramsey.CoreTailScale.Result
public import Ramsey.CoreSpaceScale.Result

/-! # Feasibility of the two projection bounds -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreRates

theorem result : CoreMix.ScaleGoal :=
  feasible CoreCountScale.count CoreTailScale.result CoreSpaceScale.result

end Ramsey.CoreRates
