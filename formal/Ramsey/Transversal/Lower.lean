module
public import Ramsey.Transversal.Asymptotic
public import Ramsey.Transversal.Count
public import Ramsey.Transversal.Dense
public import Ramsey.Transversal.Fill
public import Ramsey.Transversal.Order
public import Ramsey.Transversal.Reserve
public import Ramsey.Transversal.Reservoir
public import Ramsey.Transversal.Sampling
public import Ramsey.Transversal.Step

/-! # The transversal counting theorem below the threshold -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

theorem sampling : SamplingGoal :=
  sampling_of_all reserve_bound score_count one_step

theorem dense : DenseGoal :=
  dense_of_all reservoir_bound fill order sampling asymptotic

end Ramsey.Transversal
