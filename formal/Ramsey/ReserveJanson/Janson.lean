module
public import Ramsey.ReserveJanson.Force
public import Ramsey.ReserveJanson.Laplace
public import Ramsey.ReserveJanson.Projection

/-! # The weighted zero-hit bound

Write C for the weighted sum of the normalized hit indicators. Forcing the
bits of one hit gives an exact change of measure. The expected increase of
C against a decreasing weight is controlled by one row of the overlap sum.
Applying this to exp(-t C) gives the required differential inequality.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {X B : Type} [Fintype X]

def weightedHits (A : X → Finset B) (w : X → ℝ) (g : B → Bool) : ℝ :=
  ∑ x, w x * density (A x) g

theorem weightedHits_mono (A : X → Finset B) {w : X → ℝ} (hw : Distribution w) :
    Monotone (weightedHits A w) := by
  intro g k hg
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw.1 x)
  by_cases h : Hit (A x) g
  · have hk : Hit (A x) k := by
      intro b hb
      apply Bool.eq_true_of_true_le
      rw [← h b hb]
      exact hg b
    rw [density, density, flag, flag, ite_eq_left h, ite_eq_left hk]
  rw [density, flag, ite_eq_right h, mul_zero]
  exact density_nonneg _ _

variable [Fintype B] [DecidableEq B]

/-- Bound an entire row of over-counting after a prescribed bit set is forced. -/
theorem forced_row (A : X → Finset B) {w : X → ℝ} (hw : Distribution w)
    (S : Finset B) (f : (B → Bool) → ℝ) (hf : Antitone f) (hp : ∀ g, 0 ≤ f g) :
    (𝔼 g, (weightedHits A w (force S g) - weightedHits A w g) * f g) ≤
      (∑ y, w y * cost (S ∩ A y).card) * 𝔼 g, f g := by
  have row (y : X) :
      (𝔼 g, (density (A y) (force S g) - density (A y) g) * f g) ≤
        cost (S ∩ A y).card * 𝔼 g, f g := by
    calc
      _ ≤ 𝔼 g, cost (S ∩ A y).card * (density (A y \ S) g * f g) := by
        refine expect_le_expect fun g _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (density_increment _ _ _) (hp g)
      _ ≤ _ := by
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left (average_density_le _ hf) (cost_nonneg _)
  calc
    _ = ∑ y, w y * 𝔼 g, (density (A y) (force S g) - density (A y) g) * f g := by
      simp only [weightedHits, ← sum_sub_distrib, ← mul_sub, sum_mul, mul_assoc,
        expect_sum_comm, mul_expect]
    _ ≤ ∑ y, w y * (cost (S ∩ A y).card * 𝔼 g, f g) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (row y) (hw.1 y)
    _ = _ := by simp only [sum_mul, mul_assoc]

private theorem tangent (t u v : ℝ) :
    exp (-t * u) - t * ((v - u) * exp (-t * u)) ≤ exp (-t * v) := by
  calc
    _ = (-t * (v - u) + 1) * exp (-t * u) := by ring
    _ ≤ exp (-t * (v - u)) * exp (-t * u) :=
      mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem tilted_bound (A : X → Finset B) {w : X → ℝ} (hw : Distribution w)
    (t : ℝ) (ht : 0 ≤ t) :
    (1 - t * energy A w) * laplace (weightedHits A w) t ≤ tilted (weightedHits A w) t := by
  let C := weightedHits A w
  let f (g : B → Bool) := exp (-t * C g)
  let P := 𝔼 g, f g
  let R (x : X) := ∑ y, w y * cost (A x ∩ A y).card
  have hf : Antitone f := by
    intro g k hg
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (weightedHits_mono A hw hg) (neg_nonpos.mpr ht))
  have row (x : X) : P - t * (R x * P) ≤ 𝔼 g, density (A x) g * f g := by
    calc
      _ ≤ P - t * 𝔼 g, (C (force (A x) g) - C g) * f g := by
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left
          (forced_row A hw (A x) f hf (fun _ => (exp_pos _).le)) ht) _
      _ = 𝔼 g, (f g - t * ((C (force (A x) g) - C g) * f g)) := by
        rw [expect_sub_distrib, ← mul_expect]
      _ ≤ 𝔼 g, f (force (A x) g) := expect_le_expect fun g _ => tangent t _ _
      _ = _ := average_force _ _
  calc
    _ = (∑ x, w x) * P - t * ((∑ x, w x * R x) * P) := by
      change (1 - t * ∑ x, w x * R x) * P = _
      rw [hw.2]
      ring
    _ = ∑ x, w x * (P - t * (R x * P)) := by
      rw [sum_mul, sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, w x * 𝔼 g, density (A x) g * f g :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (row x) (hw.1 x)
    _ = _ := by
      change _ = 𝔼 g, weightedHits A w g * f g
      simp only [weightedHits, sum_mul, mul_assoc, expect_sum_comm, mul_expect]

theorem janson : JansonGoal := by
  intro X B _ _ _ A w D hw hD hE
  calc
    _ ≤ laplace (weightedHits A w) (1 / D) := by
      refine expect_le_expect fun g _ => ?_
      by_cases h : Miss A g
      · have hx (x : X) : ¬ Hit (A x) g := fun hx => h ⟨x, hx⟩
        simp [flag, h, weightedHits, density, hx]
      rw [flag, ite_eq_right h]
      exact (exp_pos _).le
    _ ≤ _ := by
      apply laplace_bound _ D hD
      intro t ht
      refine le_trans ?_ (tilted_bound A hw t ht)
      refine mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun _ _ => (exp_pos _).le)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hE ht) _

end Ramsey.ReserveJanson
