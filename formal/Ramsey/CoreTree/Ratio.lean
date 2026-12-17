module
public import Ramsey.CoreTree.Goal
public import Ramsey.ReserveJanson.Optimum

/-! # Converting the minimum support ratio to a tree approximation factor -/

@[expose] public section
noncomputable section
open BinaryRamsey
open scoped Classical
namespace Ramsey.CoreTree

variable {m u : ℕ} {ε a : ℝ}

theorem leaves_le (m : ℕ) :
    (leaves m : ℝ) ≤ 4/9 * Fintype.card (ClauseIndex m) := by
  rw [leaves,count,clause_index_card]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ReserveJanson.ratio_upper m) (by positivity)

theorem compare (hm : 0 < m) (ha : 0 < a) (ha' : a ≤ 1/9) (he : 6*a ≤ ε)
    (hr : |(u : ℝ) / Fintype.card (ClauseIndex m) - 4/9| ≤ a) :
    0 < u ∧ (leaves m : ℝ) ≤ (1+ε) * u ∧
      (2*(leaves m : ℝ)-1) ≤ (1+ε) * (2*(u : ℝ)-1) := by
  let C : ℝ := Fintype.card (ClauseIndex m)
  have hc : 0 < C := by
    unfold C
    rw [clause_index_card]
    have h₁ : 0 < (3*m).choose 2 := Nat.choose_pos (by omega)
    positivity
  have hl : (4/9 - a) * C ≤ u := by
    rw [← le_div_iff₀ hc]
    linarith only [(abs_le.mp hr).1]
  have h₃ : C ≤ 3 * u := by
    linarith only [hl, mul_le_mul_of_nonneg_right ha' hc.le]
  have hu : 0 < u := Nat.cast_pos.mp (show (0 : ℝ) < u by linarith only [h₃,hc])
  have ht : (leaves m : ℝ) ≤ 4/9 * C := leaves_le m
  have hd : 2 * ((leaves m : ℝ) - u) ≤ ε * u := by
    linarith only [ht,hl,mul_le_mul_of_nonneg_left h₃ ha.le,
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) u)]
  have hp : 0 < ε := by linarith only [ha,he]
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  refine ⟨hu,?_,?_⟩
  · linarith only [hd,show (0 : ℝ) ≤ ε*u by positivity]
  · linarith only [hd,mul_le_mul_of_nonneg_left hu' hp.le]

end Ramsey.CoreTree
