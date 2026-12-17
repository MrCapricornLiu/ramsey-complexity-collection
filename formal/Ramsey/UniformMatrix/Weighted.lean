module
public import Ramsey.UniformMatrix.Result
public import Ramsey.UniformMatrix.Lists
public import Ramsey.UniformMatrix.Prediction

/-! # Uniform weighted compensation and one-step prediction -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

theorem weightedResult : WeightedGoal := by
  intro a ha
  filter_upwards [allResult a ha, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn'
  intro V _ hV
  refine le_trans ?_ (hn V hV)
  refine expect_le_expect fun g _ => ?_
  have hs : (∀ c, AllScales g c n a) → ∀ c, Weighted g c n a :=
    fun h c => (h c).weighted hn'
  unfold flag
  split_ifs <;> norm_num
  tauto

end Ramsey.UniformMatrix
