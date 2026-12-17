module
public import Ramsey.Transversal.Cost
public import Ramsey.Transversal.Lower
public import Ramsey.Transversal.Moment
public import Ramsey.Transversal.Template
public import Ramsey.Transversal.Upper

/-! # Matching obstructions and the counting threshold -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

theorem upper : UpperGoal := upper_of_all moment cost template

theorem ambient_upper : AmbientUpperGoal :=
  ambient_upper_of_all ambient_moment ambient_cost template

end Ramsey.Transversal
