module
public import Ramsey.CoreMix.Combine
public import Ramsey.CoreMix.Joint
public import Ramsey.CoreLocal.Result

/-! # The checked finite law and the record interface -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

theorem joint : JointGoal := joint_of CoreLocal.induced

theorem combine : CombineGoal := combine_of CoreLocal.preparedTrim joint

end Ramsey.CoreMix
