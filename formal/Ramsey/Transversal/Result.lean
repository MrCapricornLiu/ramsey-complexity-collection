module
public import Ramsey.Transversal.Clause
public import Ramsey.Transversal.Peel
public import Ramsey.Transversal.Round
public import Ramsey.Transversal.Scales
public import Ramsey.Transversal.Sharp
public import Ramsey.Transversal.Total

/-! # The total-cost theorem -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

theorem total : TotalGoal := total_of_all peel round_lists scales

theorem small_families : ClauseGoal := clause_bound total

end Ramsey.Transversal
