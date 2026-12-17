module
public import Ramsey.LayerRank.Regular

/-! # Uniform finite rank estimates for ordered layers -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank


/-- All five bounds hold with the same explicit constant, at every size t ≥ 4.
The estimates place no upper bound on the number of layers. -/
theorem bounds {t : ℕ} (ht : 4 ≤ t) : Ramsey.Triangular.RankBounds t 256 where
  tail r _ _ _ _ _ hS := tail_bound ht r hS
  mass _ hr _ _ _ _ hS := mass_bound ht hr hS
  small _ _ _ _ _ _ _ x hS hJ := small_bound ht hS hJ x
  large _ _ _ _ _ _ _ x hS hJ := large_bound ht hS hJ x
  three _ _ _ _ _ _ x hS hJ he h₂ h₀ := three_bound ht hS hJ x he h₂ h₀

theorem result : Ramsey.Triangular.RankGoal := by
  refine ⟨256, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with t ht
  exact bounds ht

end Ramsey.LayerRank
