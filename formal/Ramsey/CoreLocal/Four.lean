module
public import Ramsey.CoreLocal.FourLower
public import Ramsey.CoreLocal.FourUpper

/-! # Four-cycles on a mixed space and on the uniform position set -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition
variable {I V : Type} [Fintype I] [Fintype V]

theorem sum_mixed (p : I → V → ℝ) (f : I × V → ℝ) :
    (∑ x, mixedWeight p x * f x) = 𝔼 i, ∑ a, p i a * f (i,a) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, mixedWeight,
    div_mul_eq_mul_div, sum_div]

theorem mixed : MixedGoal := by
  intro I V _ _ p U
  unfold four mixedC4 lifted
  simp_rw [sum_mixed]
  simp only [mul_expect, ← expect_sum_comm]
  rfl

def uniform (I : Type) [Fintype I] (_ : I) : ℝ := 1 / Fintype.card I

theorem uniform_mass [Nonempty I] : (∑ i, uniform I i) = 1 := by
  simp [uniform, Fintype.card_ne_zero]

theorem uniform_nonneg (i : I) : 0 ≤ uniform I i := by unfold uniform; positivity

theorem uniform_four (J : I → I → ℝ) : four (uniform I) J = c4 J := by
  have eq (f : I → ℝ) : (∑ i, uniform I i * f i) = 𝔼 i, f i := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [uniform, ← mul_sum, div_eq_inv_mul]
  unfold four c4 cycle
  simp_rw [eq]

theorem uniform_rectangle (J : I → I → ℝ) (S T : Finset I) :
    rectangle (uniform I) J S T = (∑ i ∈ S, ∑ j ∈ T, J i j) / (Fintype.card I : ℝ)^2 := by
  simp only [rectangle, uniform, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem c4_nonneg [Nonempty I] {J : I → I → ℝ} (hs : ∀ i j, J i j = J j i) :
    0 ≤ c4 J := by
  rw [← uniform_four]
  exact (by positivity : 0 ≤ |rectangle (uniform I) J ∅ ∅|^4).trans
    (cut_of_four uniform_nonneg uniform_mass hs ∅ ∅)

theorem c4_of_mass [Nonempty I] {J H : I → I → ℝ} (hs : ∀ i j, (J-H) i j = (J-H) j i)
    {S : Finset I} {θ : ℝ} (ht : 0 < θ)
    (h : θ*(Fintype.card I : ℝ)^2 < |mass J S - mass H S|) :
    16*θ^4 ≤ c4 (J-H) := by
  rw [← uniform_four]
  refine le_trans ?_ (cut_of_four uniform_nonneg uniform_mass hs S S)
  have he : rectangle (uniform I) (J-H) S S =
      (2*(mass J S - mass H S)) / (Fintype.card I : ℝ)^2 := by
    rw [uniform_rectangle]
    simp only [Pi.sub_apply, sum_sub_distrib, mass]
    ring
  rw [he, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (sq_nonneg (Fintype.card I : ℝ)), show 16*θ^4 = (2*θ)^4 by ring]
  apply pow_le_pow_left₀ (by positivity) _ 4
  rw [le_div_iff₀ (by positivity)]
  linarith

end Ramsey.CoreLocal
