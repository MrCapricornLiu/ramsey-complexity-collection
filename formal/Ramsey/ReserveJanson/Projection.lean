module
public import Ramsey.ReserveJanson.Goal

/-! # From the largest projection atoms to the weighted overlap sum -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by
  unfold cost
  split <;> positivity

theorem cost_mono : Monotone cost := by
  intro a b hab
  by_cases h : a = 0
  · rw [h, cost, ite_eq_left rfl]
    exact cost_nonneg _
  have hb : b ≠ 0 := (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) hab).ne'
  rw [cost, cost, ite_eq_right h, ite_eq_right hb]
  exact pow_le_pow_right₀ (by norm_num) hab

variable {X I V : Type} [Fintype I]

/-- One term at the exact set of agreements pays the full pair cost. -/
private theorem one_pair (v : X → I → V) (e : Finset I → ℕ) (x y : X)
    (n : ℕ) (h : n ≤ e (agree v x y)) :
    cost n ≤ ∑ U : Finset I, flag (∀ i ∈ U, v x i = v y i) * cost (e U) := by
  have ha : ∀ i ∈ agree v x y, v x i = v y i :=
    fun _ hi => (mem_filter.mp hi).2
  calc
    _ ≤ cost (e (agree v x y)) := cost_mono h
    _ = flag (∀ i ∈ agree v x y, v x i = v y i) * cost (e (agree v x y)) := by
      rw [flag, ite_eq_left ha, one_mul]
    _ ≤ _ := by
      refine single_le_sum (f := fun U : Finset I =>
        flag (∀ i ∈ U, v x i = v y i) * cost (e U)) ?_ (mem_univ (agree v x y))
      intro U _
      refine mul_nonneg ?_ (cost_nonneg _)
      unfold flag
      split <;> norm_num

theorem projection_bound : ProjectionGoal := by
  intro X B I V _ _ _ _ A v w e M hw hs hp
  have row (x : X) : (∑ y, w y * cost (A x ∩ A y).card) ≤
      ∑ U : Finset I, M U * cost (e U) := by
    calc
      _ ≤ ∑ y, w y * ∑ U : Finset I, flag (∀ i ∈ U, v x i = v y i) * cost (e U) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (one_pair v e x y _ (hs x y)) (hw.1 y)
      _ = ∑ U : Finset I, projection v w U x * cost (e U) := by
        simp only [projection, mul_sum, sum_mul, mul_assoc]
        rw [sum_comm]
      _ ≤ _ := by
        refine sum_le_sum fun U _ => ?_
        by_cases h : e U = 0
        · simp [cost, h]
        exact mul_le_mul_of_nonneg_right (hp U (Nat.pos_of_ne_zero h) x) (cost_nonneg _)
  unfold energy
  calc
    _ ≤ ∑ x, w x * ∑ U : Finset I, M U * cost (e U) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (row x) (hw.1 x)
    _ = _ := by rw [← sum_mul, hw.2, one_mul]

end Ramsey.ReserveJanson
