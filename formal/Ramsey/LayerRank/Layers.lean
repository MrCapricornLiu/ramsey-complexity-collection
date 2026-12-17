module
public import Ramsey.LayerRank.Discount

/-! # Independent layer products before and after pinning -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} {t r : ℕ}

def layer (x : Labels I t r) (l : Fin r) : World I (t-1) := fun i => x i l

def transpose (I : Type) (t r : ℕ) : Labels I t r ≃ (Fin r → World I (t-1)) where
  toFun := layer
  invFun y i l := y l i
  left_inv _ := rfl
  right_inv _ := rfl

theorem layer_pin (J : Finset I) (x y : Labels I t r) (l : Fin r) :
    layer (pin J x y) l = pin J (layer x l) (layer y l) := by
  funext i
  by_cases hi : i ∈ J <;> simp [pin, layer, hi]

theorem layer_loss (x : Labels I t r) (S : Finset I) :
    (g x S : ℝ) = ∑ l, (loss (layer x l) S : ℝ) := by
  rw [g, Nat.cast_sum]
  rfl

theorem sum_layers (f : Fin r → ℝ) :
    (∑ l, f l)^2 ≤ (r:ℝ) * ∑ l, (f l)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1:ℝ)) f

variable [LinearOrder I]

theorem layer_cut (x : Labels I t r) (S : Finset I) (l : Fin r) :
    cut x S l = defect (layer x l) S := rfl

theorem layer_free (x : Labels I t r) (S : Finset I) :
    mark (free x S) = ∏ l, mark (clean (layer x l) S) :=
  mark_all (fun l => clean (layer x l) S)

def squares (x : Labels I t r) (S : Finset I) : ℝ :=
  ∑ l, (defect (layer x l) S : ℝ)^2

theorem layer_Z (x : Labels I t r) (S : Finset I) :
    (Z x S : ℝ) = ∑ l, (defect (layer x l) S : ℝ) := by
  rw [Z, Nat.cast_sum]
  rfl

theorem Z_bound (x : Labels I t r) (S : Finset I) :
    (Z x S : ℝ)^2 ≤ r * squares x S := by
  rw [layer_Z]
  exact sum_layers _

theorem free_indicator (x : Labels I t r) (S : Finset I)
    (f : Fin r → World I (t-1) → ℝ) :
    mark (free x S) * two (∑ l, f l (layer x l)) =
      ∏ l, mark (clean (layer x l) S) * two (f l (layer x l)) := by
  rw [layer_free, two_sum, prod_mul_distrib]

variable [Fintype I]

theorem independent_layers (f : Fin r → World I (t-1) → ℝ) :
    (𝔼 x : Labels I t r, ∏ l, f l (layer x l)) =
      ∏ l, 𝔼 y, f l y := by
  rw [← avg_product f]
  exact Fintype.expect_equiv (transpose I t r) _ _ (fun _ => rfl)

theorem independent_pinned (J : Finset I) (x : Labels I t r)
    (f : Fin r → World I (t-1) → ℝ) :
    condAvg J x (fun y => ∏ l, f l (layer y l)) =
      ∏ l, condAvg J (layer x l) (f l) := by
  simp_rw [cond_eq, layer_pin]
  exact independent_layers (t := t) (fun l y => f l (pin J (layer x l) y))

theorem product_bound (S : Finset I) (f : Fin r → World I (t-1) → ℝ)
    (B : Fin r → ℝ)
    (hb : ∀ l, (𝔼 y, mark (clean y S) * two (f l y)) ≤ two (B l)) :
    (𝔼 x : Labels I t r, mark (free x S) * two (∑ l, f l (layer x l))) ≤
      two (∑ l, B l) := by
  simp_rw [free_indicator]
  rw [independent_layers (t := t) (fun l y => mark (clean y S) * two (f l y)), two_sum]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg (mark_nonneg _) (two_nn _)) (fun l _ => hb l)

theorem pinned_product (S J : Finset I) (x : Labels I t r) (f : Fin r → World I (t-1) → ℝ)
    (B : Fin r → ℝ)
    (hb : ∀ l, condAvg J (layer x l) (fun y => mark (clean y S) * two (f l y)) ≤ two (B l)) :
    condAvg J x (fun y => mark (free y S) * two (∑ l, f l (layer y l))) ≤
      two (∑ l, B l) := by
  simp_rw [free_indicator]
  rw [independent_pinned J x (fun l y => mark (clean y S) * two (f l y)), two_sum]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg (mark_nonneg _) (two_nn _)) (fun l _ => hb l)

theorem layers_moment (S : Finset I) {σ B : ℝ}
    (hb : (𝔼 y : World I (t-1), mark (clean y S) *
      two (edges t + σ * (defect y S : ℝ)^2)) ≤ two B) :
    (𝔼 x : Labels I t r, mark (free x S) * two (r * edges t + σ * squares x S)) ≤
      two (r * B) := by
  have he := product_bound (t := t) S
    (fun (_ : Fin r) y => edges t + σ * (defect y S : ℝ)^2)
    (fun _ => B) (fun _ => hb)
  simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, squares] using he

theorem small_bound (ht : 4 ≤ t) {S J : Finset I} (hS : S.card = t) (hJ : J ⊆ S)
    (x : Labels I t r) :
    condAvg J x (fun y => mark (free y S)) ≤
      two (-(r:ℝ) * edges t + t * (Z x J : ℝ) +
        256*r*((J.card:ℝ)^2 + (bits t)^2)) := by
  simp_rw [layer_free]
  rw [independent_pinned J x (fun _ y => mark (clean y S))]
  refine (prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => mark_nonneg _)
    (fun l _ => one_small ht hS hJ (layer x l))).trans ?_
  rw [← two_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, layer_Z]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (congrArg two (by ring))

theorem three_bound (ht : 4 ≤ t) {S J e : Finset I} (hS : S.card = t) (hJ : J ⊆ S)
    (x : Labels I t 1) (he : e ⊆ J) (h₂ : e.card = 2) (h₀ : g x e = 0) :
    condAvg J x (fun y => mark (free y S)) ≤
      two (-edges t + ((J.card:ℝ)-2)*t - (J.card:ℝ)^2/2 +
        3*J.card/2 + 256*(bits t)^2) := by
  simp_rw [layer_free]
  rw [independent_pinned J x (fun _ y => mark (clean y S)), Fintype.prod_unique]
  rw [g, Fintype.sum_unique] at h₀
  exact one_pair ht hS hJ _ he h₂ h₀

end Ramsey.LayerRank
