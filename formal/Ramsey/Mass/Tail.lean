module
public import Ramsey.Mass.Defs

@[expose] public section

/-! # A finite lower tail for weighted independent signs -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

private theorem bit_cosh (c : Bool) (t : ℝ) :
    (𝔼 b : Bool, Real.exp ((2 * flag (b = c) - 1) * t)) = Real.cosh t := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, Real.cosh_eq]
  cases c <;> norm_num [flag, add_comm]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Factor the exponential moment over independent fair bits. -/
theorem sign_moment (c : Bool) (a : ι → ℝ) :
    (𝔼 w : ι → Bool, Real.exp (∑ i, (2 * flag (w i = c) - 1) * a i)) ≤
      Real.exp (∑ i, a i ^ 2 / 2) := by
  calc
    _ = ∏ i, Real.cosh (a i) := by
      simp_rw [← bit_cosh c, Fintype.expect_eq_sum_div_card, Real.exp_sum]
      rw [prod_div_distrib, Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun,
        Nat.cast_pow]
    _ ≤ _ := by
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
        (fun i _ => Real.cosh_le_exp_half_sq _)

/-- The bound uses any upper bound M on the number of coordinates.
The scale B allows the two directions of each edge to have weight B each. -/
theorem sign_lower_tail (c : Bool) (a : ι → ℝ) {B δ M : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hM : (Fintype.card ι : ℝ) ≤ M)
    (ha : ∀ i, |a i| ≤ 2 * B) :
    (𝔼 w : ι → Bool, flag ((∑ i, (2 * flag (w i = c) - 1) * a i) < -(δ/8 * B * M))) ≤
      Real.exp (-(δ^2 * M / 512)) := by
  let t := δ / (32 * B)
  let X := fun w : ι → Bool => ∑ i, (2 * flag (w i = c) - 1) * a i
  have ht : 0 < t := by unfold t; positivity
  have hs (i : ι) : (-t * a i)^2 / 2 ≤ δ^2 / 512 := by
    calc
      _ ≤ (t * (2 * B))^2 / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [sq_le_sq, abs_mul, abs_neg, abs_of_pos ht,
          abs_of_pos (by positivity : 0 < t * (2 * B))]
        exact mul_le_mul_of_nonneg_left (ha i) ht.le
      _ = _ := by unfold t; field_simp; ring
  have hm : (𝔼 w, Real.exp (-t * X w)) ≤ Real.exp (δ^2 * M / 512) := by
    have h (w : ι → Bool) : -t * X w =
        ∑ i, (2 * flag (w i = c) - 1) * (-t * a i) := by
      unfold X
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    simp_rw [h]
    refine (sign_moment c (fun i => -t * a i)).trans (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ ∑ _i : ι, δ^2 / 512 := sum_le_sum fun i _ => hs i
      _ = Fintype.card ι * (δ^2 / 512) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ M * (δ^2 / 512) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = _ := by ring
  change (𝔼 w, flag (X w < -(δ/8 * B * M))) ≤ _
  calc
    _ ≤ Real.exp (δ^2 * M / 512) / Real.exp (δ^2 * M / 256) := by
      rw [le_div_iff₀ (Real.exp_pos _), expect_mul]
      refine le_trans (expect_le_expect fun w _ => ?_) hm
      by_cases hw : X w < -(δ/8 * B * M)
      · rw [flag, ite_eq_left hw, one_mul, Real.exp_le_exp]
        calc
          _ = -t * -(δ/8 * B * M) := by unfold t; field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonpos_left hw.le (neg_nonpos.mpr ht.le)
      · rw [flag, ite_eq_right hw, zero_mul]
        exact (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

end Ramsey.Mass
