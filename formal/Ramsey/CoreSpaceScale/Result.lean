module
public import Ramsey.CoreSpaceScale.Alphabet
public import Ramsey.CoreSpaceScale.Buckets

/-! # Joint choice of the alphabet for all sufficiently large bucket widths -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreSpaceScale

open ReserveJanson Filter Topology

theorem result : Goal := by
  intro a σ ha ha' _ hσ M
  obtain ⟨ζ,L,hζ,hζ',hl⟩ := alphabet ha ha' (M^2)
  refine ⟨ζ,L,hζ,hζ',?_⟩
  filter_upwards [eventually_ge_atTop 1, bucket_size, cubic ha, hl] with m hm hq hc hL
  have h : (2:ℝ)^m ≤ 6*m*bucketSize m := by exact_mod_cast hq.2.2.1
  have hr := residual_bound hm h hc
  exact ⟨hL.1,hL.2.1,inverse_bound hm ha' hσ hr,label_bound hL.2.2 hr,full_bound hm h⟩

end Ramsey.CoreSpaceScale
