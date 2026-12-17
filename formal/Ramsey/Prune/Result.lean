module
public import Ramsey.Prune.EndpointGoal
public import Ramsey.Prune.Corollaries
public import Ramsey.PruneWeight.Result
public import Ramsey.PruneRandom.Result
public import Ramsey.PruneScale.Result

/-! # Lower bounds for semantic trees and for the depth of a shared proof -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

theorem finite_result : FiniteGoal := finite PruneWeight.result PruneRandom.result

theorem result : Goal := PruneScale.result finite_result

theorem endpoint : EndpointGoal := PruneScale.real_bound finite_result

theorem consequences : ConsequencesGoal := by
  intro m d t G h u g hg
  exact ⟨partition h u hg,query h u hg,fun _ => depth h u hg⟩

end Ramsey.Prune
