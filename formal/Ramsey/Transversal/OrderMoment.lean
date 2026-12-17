module
public import Ramsey.Transversal.OrderGoal
import Ramsey.Adaptive

/-! # A finite product experiment for the incoming weights

The density p is relative to the uniform law on U. Given the value u
in row i, X i u j v is the contribution from value v in row j. The
contribution of i itself vanishes, so fixing that coordinate leaves
all the other exponential factors independent.
-/

@[expose] public section
noncomputable section
open Finset Function Real
open scoped Classical BigOperators
namespace Ramsey.Transversal.OrderProof

structure Experiment (I U : Type) [Fintype I] [Fintype U] (m L κ : ℝ) where
  F : I → U → ℝ
  p : I → U → ℝ
  X : I → U → I → U → ℝ
  nonneg : ∀ i u, 0 ≤ p i u
  normal : ∀ i, (𝔼 u, p i u) = 1
  bounds : ∀ i u, 0 ≤ F i u ∧ F i u ≤ 1
  active : ∀ i u, p i u ≠ 0 → κ ≤ F i u
  cost : ∀ i, (𝔼 u, p i u * (1 - F i u)) ≤ 1 - 1/L
  diag : ∀ i u v, X i u i v = 0
  cap : ∀ i u j v, 0 ≤ X i u j v ∧ X i u j v ≤ 2/(κ*m)
  mean : ∀ i u, p i u ≠ 0 → (∑ j, 𝔼 v, p j v * X i u j v) ≤ 1 - F i u - κ

namespace Experiment

variable {I U : Type} [Fintype I] [Fintype U] {m L κ : ℝ}

private theorem product_mean (g : I → U → ℝ) :
    (𝔼 x : I → U, ∏ j, g j (x j)) = ∏ j, 𝔼 v, g j v := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

/-- Exponential estimate for the short interval of scaled contributions. -/
theorem exp_upper (hκ : 0 < κ) (hκ' : κ ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ κ/8) : exp a ≤ 1 + (1+κ/4)*a := by
  have h : (1+κ/4)*a ≤ κ/4 := by
    refine (mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1+κ/4 by positivity)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hκ' hκ.le]
  have hab : 1 ≤ (1+(1+κ/4)*a) * (1-a) := by
    linarith only [mul_le_mul_of_nonneg_left h ha]
  have he : 1-a ≤ exp (-a) := by linarith only [add_one_le_exp (-a)]
  calc
    exp a = 1 * exp a := by rw [one_mul]
    _ ≤ ((1+(1+κ/4)*a) * exp (-a)) * exp a :=
      mul_le_mul_of_nonneg_right
        (hab.trans (mul_le_mul_of_nonneg_left he (by positivity))) (exp_pos _).le
    _ = _ := by rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

def τ (κ m : ℝ) : ℝ := κ^2*m/16

private theorem exponent (hm : 0 < m) (hκ : 0 < κ) {μ r : ℝ} (hr : 0 ≤ r)
    (hμ : μ ≤ 1 - r - κ) :
    (1+κ/4)*τ κ m*μ + -(τ κ m)*(1-r-κ/2) ≤ -(κ^3*m/64) := by
  have ht : 0 ≤ τ κ m := by unfold τ; positivity
  have h₁ := mul_le_mul_of_nonneg_left hμ ht
  have h₂ := mul_le_mul_of_nonneg_left (show μ ≤ 1 by linarith) (show 0 ≤ κ*τ κ m/4 by positivity)
  unfold τ at *
  linarith only [h₁,h₂]

variable (E : Experiment I U m L κ)

def mass (x : I → U) : ℝ := ∏ j, E.p j (x j)

theorem mass_nonneg (x : I → U) : 0 ≤ E.mass x :=
  prod_nonneg fun _ _ => E.nonneg _ _

theorem mass_one : (𝔼 x, E.mass x) = 1 := by
  unfold mass
  rw [product_mean]
  simp [E.normal]

/-- A score less than one certifies the incoming bound. -/
def score (i : I) (x : I → U) : ℝ :=
  exp (τ κ m * ∑ j, E.X i (x i) j (x j)) * exp (-(τ κ m)*(1-E.F i (x i)-κ/2))

private theorem entry (hm : 0 < m) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (i : I) (u : U) (j : I) :
    (𝔼 v, E.p j v * exp (τ κ m * E.X i u j v)) ≤
      exp ((1+κ/4)*τ κ m * (𝔼 v, E.p j v * E.X i u j v)) := by
  have ht : 0 ≤ τ κ m := by unfold τ; positivity
  have point (v : U) : E.p j v * exp (τ κ m * E.X i u j v) ≤
      E.p j v + (1+κ/4)*τ κ m * (E.p j v * E.X i u j v) := by
    have hn := mul_nonneg ht (E.cap i u j v).1
    have hb : τ κ m * E.X i u j v ≤ κ/8 := by
      refine (mul_le_mul_of_nonneg_left (E.cap i u j v).2 ht).trans_eq ?_
      unfold τ
      field_simp
      ring
    refine (mul_le_mul_of_nonneg_left (exp_upper hκ hκ' hn hb) (E.nonneg j v)).trans_eq ?_
    ring
  refine (expect_le_expect (s := univ) (fun v _ => point v)).trans ?_
  rw [expect_add_distrib,← mul_expect,E.normal,add_comm]
  exact add_one_le_exp _

variable [Nonempty U]

private theorem fixed_product (g : I → U → ℝ) (i : I) (u : U)
    (hi : (𝔼 v, g i v) = 1) :
    (𝔼 x : I → U, ∏ j, g j (update x i u j)) = g i u * ∏ j, 𝔼 v, g j v := by
  let h : I → U → ℝ := fun j v => g j (if j = i then u else v)
  have hh (x : I → U) : (∏ j, g j (update x i u j)) = ∏ j, h j (x j) := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = i <;> simp [h,hj]
  simp_rw [hh]
  rw [product_mean,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (mem_univ i),hi,one_mul]
  have h₀ : (𝔼 v, h i v) = g i u := by simp [h]
  rw [h₀]
  congr 1
  exact prod_congr rfl fun j hj => by simp [h,(mem_erase.mp hj).1]

theorem marginal (i : I) (g : U → ℝ) :
    (𝔼 x, E.mass x * g (x i)) = 𝔼 u, E.p i u * g u := by
  rw [expect_resample i]
  refine expect_congr rfl fun u _ => ?_
  simp only [update_self,← expect_mul]
  unfold mass
  rw [fixed_product E.p i u (E.normal i)]
  simp [E.normal]

private theorem moment (hm : 0 < m) (hκ : 0 < κ) (hκ' : κ ≤ 1) (i : I) (u : U) :
    (𝔼 x : I → U, E.mass (update x i u) * exp (τ κ m * ∑ j, E.X i u j (update x i u j))) ≤
      E.p i u * exp ((1+κ/4)*τ κ m * ∑ j, 𝔼 v, E.p j v * E.X i u j v) := by
  let g := fun j v => E.p j v * exp (τ κ m * E.X i u j v)
  have he (x : I → U) :
      E.mass x * exp (τ κ m * ∑ j, E.X i u j (x j)) = ∏ j, g j (x j) := by
    rw [mul_sum,Real.exp_sum,mass,← prod_mul_distrib]
  have hi (v : U) : g i v = E.p i v := by simp [g,E.diag]
  have h₀ : (𝔼 v, g i v) = 1 := by simp_rw [hi]; exact E.normal i
  simp_rw [he]
  rw [fixed_product g i u h₀,hi]
  apply mul_le_mul_of_nonneg_left _ (E.nonneg i u)
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod₀
  · exact fun _ _ => expect_nonneg fun _ _ => mul_nonneg (E.nonneg _ _) (exp_pos _).le
  · exact fun j _ => E.entry hm hκ hκ' i u j

/-- Fix the priority of i and integrate the independent remaining rows.
A zero-density value gives a zero contribution even if its load is large. -/
theorem score_mean (hm : 0 < m) (hκ : 0 < κ) (hκ' : κ ≤ 1) (i : I) :
    (𝔼 x, E.mass x * E.score i x) ≤ exp (-(κ^3*m/64)) := by
  rw [expect_resample i]
  refine le_trans (b := 𝔼 u, E.p i u * exp (-(κ^3*m/64))) ?_ ?_
  · refine expect_le_expect fun u _ => ?_
    simp only [score,update_self,← mul_assoc,← expect_mul]
    refine (mul_le_mul_of_nonneg_right (E.moment hm hκ hκ' i u) (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    by_cases h : E.p i u = 0
    · rw [h,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (exponent hm hκ (E.bounds i u).1 (E.mean i u h))) (E.nonneg _ _)
  · rw [← expect_mul,E.normal,one_mul]

end Experiment
end Ramsey.Transversal.OrderProof
