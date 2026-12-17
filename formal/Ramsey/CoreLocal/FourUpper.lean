module
public import Ramsey.CoreLocal.FourGoal

/-! # Bounding four-cycle density by tests on finite rectangles -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition
variable {X : Type} [Fintype X]

private theorem signed_sum {f : X → ℝ} {ε : ℝ}
    (hf : ∀ S : Finset X, |∑ x ∈ S, f x| ≤ ε)
    (g : X → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |∑ x, g x * f x| ≤ 2*ε := by
  have he : (∑ x, |f x|) =
      (∑ x ∈ univ.filter (fun x => 0 ≤ f x), f x) -
      (∑ x ∈ univ.filter (fun x => ¬0 ≤ f x), f x) := by
    rw [← sum_filter_add_sum_filter_not univ (fun x => 0 ≤ f x), sub_eq_add_neg,
      ← sum_neg_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun x hx => ?_) (sum_congr rfl fun x hx => ?_)
    · exact abs_of_nonneg (mem_filter.mp hx).2
    · exact abs_of_nonpos (le_of_not_ge (mem_filter.mp hx).2)
  calc
    _ ≤ ∑ x, |g x * f x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |f x| := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg x)
    _ ≤ _ := by
      rw [he, two_mul]
      exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hf _) (hf _)))

theorem signed_rectangle {μ : X → ℝ} {J : X → X → ℝ} {ε : ℝ}
    (hc : CutBound μ J ε) (f g : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |∑ x, f x * ∑ y, g y * (μ x * μ y * J x y)| ≤ 4*ε := by
  rw [show 4*ε = 2*(2*ε) by ring]
  refine signed_sum ?_ _ hf
  intro S
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine signed_sum ?_ _ hg
  intro T
  rw [sum_comm]
  exact hc S T

private theorem rotate (f : X → X → X → ℝ) :
    (∑ b, ∑ c, ∑ d, f b c d) = ∑ d, ∑ b, ∑ c, f b c d := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

private theorem weighted_abs {μ : X → ℝ} (hn : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (f : X → ℝ) {r : ℝ} (hf : ∀ x, |f x| ≤ r) : |∑ x, μ x * f x| ≤ r := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, μ x * r := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hn x)]
      exact mul_le_mul_of_nonneg_left (hf _) (hn x)
    _ = r := by rw [← sum_mul, hm, one_mul]

theorem four_of_cut : FourOfCutGoal := by
  intro X _ μ J ε hn hm hb hc
  have he : four μ J =
      ∑ a, μ a * ∑ d, μ d * (J d a * ∑ b, J a b * ∑ c, J c d * (μ b * μ c * J b c)) := by
    unfold four
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [rotate]
    refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    ring
  rw [he]
  refine weighted_abs hn hm _ fun a => weighted_abs hn hm _ fun d => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb d a)).trans
    (signed_rectangle hc (J a) (fun c => J c d) (hb a) (fun c => hb c d))

end Ramsey.CoreLocal
