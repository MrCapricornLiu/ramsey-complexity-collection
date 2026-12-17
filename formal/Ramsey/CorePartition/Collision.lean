module
public import Ramsey.CorePartition.CollisionGoal

/-! # Collision bounds by six pair tests -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition


theorem pair_union (P Q : Prop) : flag (P ∨ Q) ≤ flag P + flag Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [flag,hP,hQ]

theorem collision_point {G : Type} (i j l r : G) :
    flag (¬ Distinct4 i j l r) ≤ flag (i=j) + (flag (i=l) + (flag (i=r) +
      (flag (j=l) + (flag (j=r) + flag (l=r))))) := by
  unfold Distinct4
  simp only [not_and_or, ne_eq, not_not]
  exact (pair_union _ _).trans (add_le_add le_rfl
    ((pair_union _ _).trans (add_le_add le_rfl
      ((pair_union _ _).trans (add_le_add le_rfl
        ((pair_union _ _).trans (add_le_add le_rfl (pair_union _ _))))))))

theorem group_collision : GroupCollisionGoal := by
  intro I G _ _ g ω h
  have h' : (𝔼 i, 𝔼 j, flag (g i = g j)) ≤ ω := by
    simpa only [Fintype.expect_const] using
      (expect_le_expect (s:=univ) (fun i _ => h i))
  refine (expect_le_expect fun i _ => expect_le_expect fun j _ =>
    expect_le_expect fun l _ => expect_le_expect fun r _ =>
      collision_point (g i) (g j) (g l) (g r)).trans ?_
  simp only [expect_add_distrib,Fintype.expect_const]
  linarith only [h']

theorem collision : CollisionGoal := by
  intro I _ _
  have h (i : I) : (𝔼 j : I, flag (id i = id j)) ≤ 1 / (Fintype.card I : ℝ) := by
    simp [flag]
  exact (group_collision h).trans_eq (by ring)

end Ramsey.CorePartition
