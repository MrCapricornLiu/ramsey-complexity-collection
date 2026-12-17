module
public import Ramsey.CoreTailScale.Growth
public import Ramsey.CoreTailScale.Bound

/-! # An eventual estimate uniform in all admissible large-projection budgets -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreTailScale

open CoreMix ReserveJanson Filter Topology

theorem result : Goal := by
  intro d a τ ν δ r hd _ hτ _ ha hs _ hν _ hδ
  filter_upwards [overheads ha r] with m hm
  intro b hb hη he hτ' hH hz hν' hδ' hh hr t ht ht'
  have hn : 0 ≤ b.all.height := by rw [hh]; positivity
  have hl := limit_bound hη hh hr hm.2.1
  exact tail_bound hd hτ ha hs hν hδ ht ht' hτ' he hb hH hz hν' hδ' hn hl hm.1 hm.2.2

end Ramsey.CoreTailScale
