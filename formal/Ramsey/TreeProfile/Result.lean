module
public import Ramsey.TreeProfile.Full
public import Ramsey.TreeUpper.Result

/-! # Tight regular resolution tree size for every support budget -/

@[expose] public section
namespace Ramsey.TreeProfile

theorem result : Goal :=
  finish Ramsey.TreeUpper.result

end Ramsey.TreeProfile
