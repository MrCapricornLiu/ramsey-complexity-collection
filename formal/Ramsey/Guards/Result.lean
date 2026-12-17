module
public import Ramsey.Guards.Guard
public import Ramsey.Guards.Many

/-! # Many maximum cliques and small independent sets -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical BigOperators
namespace Ramsey.Guards

theorem many : ManyGoal := many_of_guard guard

end Ramsey.Guards
