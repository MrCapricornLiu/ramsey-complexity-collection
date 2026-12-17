module
public import Ramsey.CellDag.Difference

/-! # Probability bounds with integer exponents -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

theorem exp_to_two {x : ℝ} {r : ℕ} (h : x ≤ -(r:ℝ)) :
    Real.exp x ≤ (1/2:ℝ)^r := by
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_neg,one_div,inv_pow,show (r:ℝ)=r*1 by ring,Real.exp_nat_mul]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he _)

/-- Upper tail with specified slack and an upper bound on the number of inputs. -/
theorem tail {I : Type} [Fintype I] {S : Finset I} {f : (I → Bool) → ℝ}
    (h : Uses S f) (c : Changes f) {a δ n : ℝ} {r : ℕ} {P : (I → Bool) → Prop}
    (hS : S.card ≤ n) (hn : 0 < n) (hd : 0 ≤ δ)
    (hf : ∀ x, P x → a ≤ f x) (hE : (𝔼 x, f x) + δ ≤ a)
    (hr : 4*n*r ≤ δ^2) :
    (𝔼 x, flag (P x)) ≤ (1/2:ℝ)^r := by
  let t := δ/(2*n)
  have ht : 0 ≤ t := by unfold t; positivity
  refine le_trans (b:=𝔼 x, Real.exp (t*f x)/Real.exp (t*a)) ?_ ?_
  · apply expect_le_expect
    intro x _
    rw [flag]
    split_ifs with hp
    · exact (one_le_div (Real.exp_pos _)).mpr
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf _ hp) ht))
    positivity
  rw [← expect_div]
  refine (div_le_div_of_nonneg_right (mgf S f h c t) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sub]
  apply exp_to_two
  calc
    _ ≤ n*t^2 - t*δ := by
      linarith [mul_le_mul_of_nonneg_right hS (sq_nonneg t),mul_le_mul_of_nonneg_left hE ht]
    _ = -(δ^2)/(4*n) := by unfold t; field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith

end Ramsey.CellDag
