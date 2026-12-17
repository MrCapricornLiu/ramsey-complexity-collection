module
public import Ramsey.AdaptiveCode.FiniteSum
public import Ramsey.AdaptiveCode.Window

/-! # Simultaneous semantic size over arbitrary row filtrations -/
@[expose] public section
noncomputable section
namespace Ramsey.AdaptiveCode

theorem sum_bound : SumGoal := sum_of_window window

end Ramsey.AdaptiveCode
