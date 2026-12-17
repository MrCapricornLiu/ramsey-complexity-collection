module
public import Ramsey.LayerRank.Layers

/-! # Regularity and exponential weights across all layers -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} {t r : ℕ}

def rowLoss (x : Labels I t r) (S : Finset I) (l : Fin r) : ℝ := nullity (row x l) S
def colLoss (x : Labels I t r) (S : Finset I) (l : Fin r) : ℝ := nullity (col x l) S

def squareLoss (x : Labels I t r) (S : Finset I) : ℝ :=
  ∑ l, ((rowLoss x S l)^2 + (colLoss x S l)^2)

theorem regular_iff (x : Labels I t r) (S : Finset I) :
    regular x S ↔ squareLoss x S ≤ 256 * r * t := by
  unfold regular squareLoss rowLoss colLoss
  norm_cast

theorem loss_cauchy (x : Labels I t r) (S : Finset I) :
    (g x S : ℝ)^2 ≤ r * (2 * squareLoss x S) := by
  rw [layer_loss]
  refine (sum_layers _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [squareLoss, mul_sum]
  refine sum_le_sum fun l _ => ?_
  have he : (loss (layer x l) S : ℝ) = rowLoss x S l + colLoss x S l := by
    rw [loss, Nat.cast_add]
    rfl
  rw [he]
  nlinarith only [sq_nonneg (rowLoss x S l - colLoss x S l)]

theorem regular_g {x : Labels I t r} {S : Finset I} (hreg : regular x S) :
    (g x S : ℝ) ≤ 32 * r * Real.sqrt t := by
  have he := (regular_iff x S).mp hreg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
  refine (loss_cauchy x S).trans ?_
  have hp : 0 ≤ (r:ℝ)^2 * t := by positivity
  nlinarith only [hp, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r)]

variable [LinearOrder I]

theorem squareLoss_cut (x : Labels I t r) (S : Finset I) :
    squareLoss x S ≤ 2 * squares x S := by
  rw [squareLoss, squares, mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hr : rowLoss x S l ≤ defect (layer x l) S := by
    change (nullity (lead false (layer x l)) S : ℝ) ≤ _
    exact_mod_cast defect_row (layer x l) S
  have hc : colLoss x S l ≤ defect (layer x l) S := by
    change (nullity (mate false (layer x l)) S : ℝ) ≤ _
    exact_mod_cast defect_col (layer x l) S
  rw [two_mul]
  exact add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)

theorem irregular_cut {x : Labels I t r} {S : Finset I} (h : ¬ regular x S) :
    16 * (r:ℝ) * t ≤ (1/4:ℝ) * squares x S := by
  have he := (not_le.mp (mt (regular_iff x S).mpr h)).le
  have hp : 0 ≤ (r:ℝ)*t := by positivity
  linarith [squareLoss_cut x S]

theorem weight_le (hr : 2 ≤ r) (x : Labels I t r) (S : Finset I) :
    weight S x ≤ mark (free x S) * two (r * edges t + (17/36:ℝ) * squares x S) := by
  unfold weight
  refine mul_le_mul (mark_mono And.left) (two_mono (add_le_add_right ?_ _))
    (two_nn _) (mark_nonneg _)
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [div_le_iff₀ hp]
  linarith only [Z_bound x S]

variable [Fintype I]

theorem mass_bound (ht : 4 ≤ t) (hr : 2 ≤ r) {S : Finset I} (hS : S.card = t) :
    (𝔼 x : Labels I t r, weight S x) ≤ two (256 * r * (bits t)^2) := by
  refine (expect_le_expect (fun x _ => weight_le hr x S)).trans
    ((layers_moment S (mass_moment ht hS)).trans ?_)
  exact le_of_eq (congrArg two (by ring))

theorem tail_bound (ht : 4 ≤ t) (r : ℕ) {S : Finset I} (hS : S.card = t) :
    (𝔼 x : Labels I t r, mark (free x S ∧ ¬ regular x S)) ≤
      two (-(r:ℝ) * edges t - 12*r*t) := by
  apply le_of_mul_le_mul_right _ (two_pos (r * edges t + 16*r*t))
  rw [← two_add, show -(r:ℝ) * edges t - 12*r*t + (r * edges t + 16*r*t) =
    r*(4*t) by ring, expect_mul]
  refine le_trans ?_ (layers_moment (r := r) S (tail_moment ht hS))
  refine expect_le_expect fun x _ => ?_
  by_cases hx : free x S ∧ ¬ regular x S
  · rw [mark_of hx, mark_of hx.1, one_mul, one_mul]
    exact two_mono (add_le_add_right (irregular_cut hx.2) _)
  · rw [mark_not hx, zero_mul]
    exact mul_nonneg (mark_nonneg _) (two_nn _)

omit [Fintype I] in
theorem remove_discount (x : Labels I t r) (S : Finset I) {m : ℝ} (hm : 0 ≤ m) :
    mark (free x S ∧ regular x S) ≤
      mark (free x S) * two (-m * g x S) * two (32 * r * m * Real.sqrt t) := by
  rw [mul_assoc, ← two_add]
  by_cases hx : free x S ∧ regular x S
  · rw [mark_of hx, mark_of hx.1, one_mul]
    have he := mul_le_mul_of_nonneg_left (regular_g hx.2) hm
    exact two_zero.ge.trans (two_mono (by linarith only [he]))
  · rw [mark_not hx]
    exact mul_nonneg (mark_nonneg _) (two_nn _)

theorem discount_product (ht : 4 ≤ t) {S J : Finset I} (hS : S.card = t) (hJ : J ⊆ S)
    (x : Labels I t r) :
    condAvg J x (fun y => mark (free y S) * two (-((t:ℝ) - J.card) * g y S)) ≤
      two (r * (-edges t + edges J.card + 2*((t:ℝ)-J.card))) := by
  have he := pinned_product S J x
    (fun _ y => -((t:ℝ) - J.card) * (loss y S : ℝ))
    (fun _ => -edges t + edges J.card + 2*((t:ℝ)-J.card))
    (fun l => one_large ht hS hJ (layer x l))
  simpa only [layer_loss, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] using he

theorem large_bound (ht : 4 ≤ t) {S J : Finset I} (hS : S.card = t) (hJ : J ⊆ S)
    (x : Labels I t r) :
    condAvg J x (fun y => mark (free y S ∧ regular y S)) ≤
      two (-(r:ℝ) * edges t + r * edges J.card + 64*r*((t:ℝ)-J.card)*Real.sqrt t) := by
  have hm : 0 ≤ (t:ℝ) - J.card := sub_nonneg.mpr (by
    exact_mod_cast (card_le_card hJ).trans hS.le)
  have hp : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr (by
    exact_mod_cast (show 1 ≤ t by omega))
  have he := mul_le_mul_of_nonneg_right (discount_product ht hS hJ x)
    (two_nn (32*r*((t:ℝ)-J.card)*Real.sqrt t))
  rw [cond_eq, expect_mul, ← two_add] at he
  rw [cond_eq]
  refine (expect_le_expect fun y _ => remove_discount (pin J x y) S hm).trans
    (he.trans (two_mono ?_))
  have hn := mul_nonneg (Nat.cast_nonneg r) hm
  linarith only [hn, mul_le_mul_of_nonneg_left hp hn]

end Ramsey.LayerRank
