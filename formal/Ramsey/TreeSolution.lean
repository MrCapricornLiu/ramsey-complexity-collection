module
public import Ramsey.Postorder
public import Ramsey.Solution

@[expose] public section

/-! # Passage from the original DAG challenge to the original tree challenge -/

noncomputable section
open Filter Topology
open scoped BigOperators Classical
namespace BinaryRamsey.ParityTree

theorem of_dag {m : ℕ} {G : SimpleGraph (Vertex m)} {c : ℝ}
    (h : BinaryRamsey.Hard c G) : Hard c G :=
  ⟨h.1,fun n tree => h.2 n tree.postorder.choose⟩

theorem success_ge (c : ℝ) (m : ℕ) : BinaryRamsey.success c m ≤ success c m := by
  unfold BinaryRamsey.success success
  apply Finset.expect_le_expect
  intro G _
  by_cases h : BinaryRamsey.Hard c G
  · simp [h, of_dag h]
  · simp only [ite_eq_right h]
    split <;> norm_num

theorem finite : FiniteGoal :=
  fun m hm => (BinaryRamsey.finite_bound m hm).trans (success_ge _ _)

theorem limit : Tendsto (success (1 / 2^37)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le BinaryRamsey.success_limit
    tendsto_const_nhds (success_ge _) ?_
  intro m
  apply Finset.expect_le Finset.univ_nonempty
  intro G _
  split <;> norm_num

theorem ramsey_tree : Goal := ⟨1/2^37,by positivity,limit⟩

end BinaryRamsey.ParityTree
