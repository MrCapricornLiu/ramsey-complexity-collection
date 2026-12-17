module
public import Ramsey.Capacity.Actual

/-! # The uniform dynamic PC degree bound and its fixed constant -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

open Filter Ramsey.Palette Ramsey.Palette.Maximum

/-- Non-asymptotic version under the original support budget. -/
theorem support_upper {m L : ℕ} (hm : 8 ≤ m) (hL : L < 2*(2^partBits m)^2)
    (p : Names m) (hp : p.support.card ≤ L)
    (g : RG m) (hg : simple g = instanceGraph p) (F : Type) [Field F] :
    PC (cliqueInputs (Positions m) F g) (2^21 * rate m L) 1 :=
  upper hm hL p ((Finset.card_le_card (changes_subset p)).trans hp) g hg F

/-- The constant 2^21 and threshold 8 work simultaneously for all
fields, support budgets, permutations and graph representations. -/
theorem result : Goal := by
  refine ⟨2^21,?_⟩
  filter_upwards [eventually_ge_atTop 8] with m hm
  exact fun _ hL => support_upper hm hL

end Ramsey.Capacity
