module
public import Ramsey.CorePartition.StableGoal
public import Ramsey.CoreLocal.Four

/-! # Comparison of four-cycle moments under pointwise domination of the law -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {X : Type} [Fintype X]

def alternating (μ ν : X → ℝ) (A : X → X → ℝ) : ℝ :=
  ∑ a, μ a * ∑ b, ν b * ∑ c, μ c * ∑ d, ν d *
    (A a b * A b c * A c d * A d a)

theorem rotate_alternating (μ ν : X → ℝ) (A : X → X → ℝ) :
    alternating μ ν A = alternating ν μ A := by
  simp only [alternating,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun a _ => by ring

theorem alternating_square (μ ν : X → ℝ) {A : X → X → ℝ} (hs : ∀ x y, A x y = A y x) :
    alternating μ ν A =
      ∑ a, μ a * ∑ c, μ c * (∑ b, ν b * (A a b * A b c))^2 := by
  simp only [alternating,sq,sum_mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [hs c d, hs d a]
  ring

theorem alternating_domination {μ ν : X → ℝ} {c : ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hν : ∀ x, 0 ≤ ν x) (hc : 0 ≤ c) (h : ∀ x, μ x ≤ c * ν x)
    {A : X → X → ℝ} (hs : ∀ x y, A x y = A y x) (ρ : X → ℝ) :
    alternating μ ρ A ≤ c^2 * alternating ν ρ A := by
  rw [alternating_square μ ρ hs,alternating_square ν ρ hs]
  simp only [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have h' : μ a * μ b ≤ c^2 * (ν a * ν b) :=
    (mul_le_mul (h a) (h b) (hμ b) (mul_nonneg hc (hν a))).trans_eq (by ring)
  rw [← mul_assoc,← mul_assoc (ν a),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)

theorem four_domination {μ ν : X → ℝ} {c : ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hν : ∀ x, 0 ≤ ν x) (hc : 0 ≤ c) (h : ∀ x, μ x ≤ c * ν x)
    {A : X → X → ℝ} (hs : ∀ x y, A x y = A y x) :
    four μ A ≤ c^4 * four ν A := by
  have he := alternating_domination hμ hν hc h hs μ
  rw [rotate_alternating ν μ A] at he
  refine he.trans ?_
  change c^2 * alternating μ ν A ≤ c^4 * alternating ν ν A
  rw [show c^4 = c^2 * c^2 by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (alternating_domination hμ hν hc h hs ν) (sq_nonneg _)

theorem domination : DominationGoal := by
  intro I V _ _ p q B c hp hq hc h hs
  rw [← mixed,← mixed]
  refine four_domination (fun x => div_nonneg (hp _ _) (Nat.cast_nonneg _))
    (fun x => div_nonneg (hq _ _) (Nat.cast_nonneg _)) hc ?_ (fun _ _ => hs _ _ _ _)
  intro x
  simp only [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _ _) (Nat.cast_nonneg _)

end Ramsey.CorePartition
