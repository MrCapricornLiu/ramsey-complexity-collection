module
public import Ramsey.CorePartition.BiasTransfer

/-! # Stable preprocessing for uniform and biased input buckets -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

theorem biased_of_partition (h : StablePartitionGoal) : StableBiasedGoal := by
  intro ν hν
  obtain ⟨M,H,hh⟩ := h (ν/256) (by positivity)
  refine ⟨M,?_⟩
  filter_upwards [Filter.eventually_ge_atTop H,Filter.eventually_gt_atTop 0] with m hm hm'
  intro q hq A p ha hp hb d
  have hk : H ≤ Fintype.card (Fin (3*m)) := by rw [Fintype.card_fin]; omega
  have : NeZero (3*m) := ⟨by omega⟩
  obtain ⟨G,hG,g,E,D,T,hT,hprep,hstable⟩ := hh hk hp ha d
  have hν' : ν/256 ≤ ν := by linarith only [hν]
  refine ⟨G,hG,g,E,D,T,?_,hprep.change hν' ?_,hstable.mono hν'⟩
  · intro i
    apply bias_size hm' hq (fun j v => (hb j v).2) i (T i)
    simpa only [Fintype.card_fin] using hT i
  have hf : Kernel (reserved g E) := edge_kernel hprep.irreflexive hprep.symmetric
  refine (bias_cycles hq hb T (rest_symm ha hprep.model hf)).trans ?_
  linarith only [hprep.cycles]

theorem uniform_of_partition (h : StablePartitionGoal) : StableUniformGoal := by
  intro ν hν
  obtain ⟨M,H,hh⟩ := h ν hν
  refine ⟨M,?_⟩
  filter_upwards [Filter.eventually_ge_atTop H,Filter.eventually_gt_atTop 0] with m hm hm'
  intro q hq A ha d
  have hk : H ≤ Fintype.card (Fin (3*m)) := by rw [Fintype.card_fin]; omega
  have : NeZero (3*m) := ⟨by omega⟩
  have hp : ProductLaw (fun (_ : Fin (3*m)) (_ : Fin q) => 1/(q:ℝ)) := by
    refine ⟨fun _ => ?_,fun _ _ => by positivity⟩
    simp [hq.ne']
  obtain ⟨G,hG,g,E,D,T,hT,hprep,hstable⟩ := hh hk hp ha d
  rw [uniform_restrict hq T] at hprep
  exact ⟨G,hG,g,E,D,T,fun i => type_size hm' hq (T i) (hT i),hprep,hstable⟩

end Ramsey.CorePartition
