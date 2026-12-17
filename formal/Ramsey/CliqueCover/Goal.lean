module
public import Ramsey.CliqueLift.Goal

/-! # A finite two-sided coordinate cover -/

@[expose] public section
namespace Ramsey.CliqueCover

/-- A natural logarithm and a uniform constant for every alphabet of size at least two. -/
def Goal : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ s : ℕ, 0 < s ∧
    (s:ℝ) ≤ 1000 * (M:ℝ)^2 * (Real.log (M:ℝ))^2 ∧ CliqueLift.Cover M s

end Ramsey.CliqueCover
