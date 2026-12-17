module
public import Ramsey.CoreMix.Consequence
public import Ramsey.CoreRates.Result
public import Ramsey.CorePartition.Stable
public import Ramsey.ReserveJanson.Minimum
public import Ramsey.ReserveJanson.Stability

/-! # The minimum unsatisfiable subformula and stability of both selectors -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

theorem typical : TypicalGoal := typical_of CoreRates.result CorePartition.stable_biased

theorem thin : ReserveJanson.ThinGoal := thin_of typical

theorem localized : ReserveJanson.LocalGoal := local_of typical

theorem minimum : ReserveJanson.MinimumGoal := ReserveJanson.minimum thin

theorem stability : ReserveJanson.StabilityGoal := ReserveJanson.stability thin localized

end Ramsey.CoreMix
