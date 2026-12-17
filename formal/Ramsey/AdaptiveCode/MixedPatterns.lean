module
public import Ramsey.AdaptiveCode.MixedPatternsGoal
public import Ramsey.AdaptiveCode.Mixed
public import Ramsey.AdaptiveCode.RankPatterns

/-! # Compress all regularity answers by a single list of rank queries -/
@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.AdaptiveCode

/-- Query all tests at once, then take the image under the numerical test
for regularity. This preserves the rank bound with a single parameter set. -/
theorem mixed_patterns (h : RankGoal) : MixedPatternsGoal := by
  intro ι X I σ J _ _ _ _ _ _ G A hA
  let M (p : J × Finset ι × Finset ι) := mixedMatrices (G p.1) (A p.1) p.2
  obtain ⟨C, hC, hc⟩ := h M (fun p =>
    mixedMatrix_entry (G p.1) (A p.1) (hA p.1) p.2.1 p.2.2)
  let answers (r : J × Finset ι × Finset ι → ℕ) (j : J) :=
    regularByRanks (fun p => r (j, p))
  refine ⟨C.image answers, ?_, (Nat.clog_mono_right 2 Finset.card_image_le).trans hc⟩
  intro F _ z
  refine Finset.mem_image.mpr ⟨_, hC F z, ?_⟩
  funext j S
  exact propext (regular_iff_ranks (G j) (A j) F z S).symm

theorem mixed_patterns_all : MixedPatternsGoal := mixed_patterns rank_patterns

end Ramsey.AdaptiveCode
