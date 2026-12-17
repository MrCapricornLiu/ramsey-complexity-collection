module
public import Ramsey.Mass.Defs

@[expose] public section

/-! # From signed rectangles to arbitrary bounded column tests -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass
variable {V : Type} [Fintype V] {W : V → V → ℝ} {δ : ℝ}

omit [Fintype V] in
theorem rect_sq (u : Rect V) (x y : V) : rect u x y ^ 2 ≤ 1 := by
  unfold rect sign
  split_ifs <;> norm_num

/-- Choose the sign in each row, then the set of columns with positive sum. -/
theorem cut_of_rect [Nonempty V]
    (h : ∀ u : Rect V, (𝔼 x, 𝔼 y, rect u x y * (1 - W x y)) ≤ δ) : Cut W δ := by
  intro B hB f hf
  let a := fun x => 𝔼 y, f y * (W x y - 1)
  let r := fun x => decide (a x ≤ 0)
  let c := fun y => 𝔼 x, sign (r x) * (1 - W x y)
  let u : Rect V := (r,fun y => decide (0 ≤ c y))
  have h₁ (x : V) : |a x| = 𝔼 y, f y * (sign (r x) * (1 - W x y)) := by
    have eq (y : V) : f y * (sign (r x) * (1 - W x y)) =
        -sign (r x) * (f y * (W x y - 1)) := by ring
    simp_rw [eq,← mul_expect]
    change |a x| = -sign (r x) * a x
    by_cases hx : a x ≤ 0
    · simp [r,sign,hx,abs_of_nonpos hx]
    · simp [r,sign,hx,abs_of_pos (not_le.mp hx)]
  have h₂ (y : V) : f y * c y ≤ B * (𝔼 x, rect u x y * (1 - W x y)) := by
    by_cases hy : 0 ≤ c y
    · simpa only [rect,u,decide_eq_true_eq,ite_eq_left hy] using
        (mul_le_mul_of_nonneg_right (hf y).2 hy)
    · simp only [rect,u,decide_eq_true_eq,ite_eq_right hy,zero_mul,Fintype.expect_const,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hf y).1 (le_of_not_ge hy)
  change (𝔼 x, |a x|) ≤ B * δ
  simp_rw [h₁]
  rw [expect_comm]
  simp_rw [← mul_expect]
  have h₃ := mul_le_mul_of_nonneg_left (h u) hB
  rw [expect_comm, mul_expect] at h₃
  exact le_trans (expect_le_expect fun y _ => h₂ y) h₃

end Ramsey.Mass
