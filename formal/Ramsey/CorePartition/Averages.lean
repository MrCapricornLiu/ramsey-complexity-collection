module
public import Ramsey.CorePartition.Goal

/-! # Basic identities for finite block averages -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition


variable {X C : Type} {μ : X → ℝ} {A B : X → X → ℝ}

theorem rect_nonneg (hμ : ∀ x, 0 ≤ μ x) (ha : ∀ x y, 0 ≤ A x y) (S T : Finset X) :
    0 ≤ rectangle μ A S T :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hμ x) (hμ y)) (ha x y)

theorem rect_mono (hμ : ∀ x, 0 ≤ μ x) (hab : ∀ x y, A x y ≤ B x y) (S T : Finset X) :
    rectangle μ A S T ≤ rectangle μ B S T :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hab x y) (mul_nonneg (hμ x) (hμ y))

theorem rect_symm (μ : X → ℝ) (ha : ∀ x y, A x y = A y x) (S T : Finset X) :
    rectangle μ A S T = rectangle μ A T S := by
  unfold rectangle
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [ha x y, mul_comm (μ x) (μ y)]

theorem rect_const (μ : X → ℝ) (r : ℝ) (S T : Finset X) :
    rectangle μ (fun _ _ => r) S T = (∑ x ∈ S, μ x) * (∑ y ∈ T, μ y) * r := by
  rw [rectangle,sum_mul_sum]
  simp only [sum_mul]

theorem rect_sub (μ : X → ℝ) (A B : X → X → ℝ) (S T : Finset X) :
    rectangle μ (fun x y => A x y - B x y) S T =
      rectangle μ A S T - rectangle μ B S T := by
  simp only [rectangle, mul_sub, sum_sub_distrib]

theorem rect_abs (hμ : ∀ x, 0 ≤ μ x) (A : X → X → ℝ) (S T : Finset X) :
    |rectangle μ A S T| ≤ rectangle μ (fun x y => |A x y|) S T := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hμ x) (hμ y))]

variable [Fintype X]

theorem density_symm (μ : X → ℝ) (ha : ∀ x y, A x y = A y x) (c : X → C) (i j : C) :
    density μ A c i j = density μ A c j i := by
  unfold density
  rw [rect_symm μ ha (cell c i) (cell c j)]
  rw [rect_symm μ (A:=fun _ _ => 1) (fun _ _ => rfl) (cell c i) (cell c j)]

theorem density_bounds (hμ : ∀ x, 0 ≤ μ x) (ha : ∀ x y, 0 ≤ A x y)
    (hb : ∀ x y, A x y ≤ 1) (c : X → C) (i j : C) :
    0 ≤ density μ A c i j ∧ density μ A c i j ≤ 1 := by
  have hd := rect_nonneg hμ (A:=fun _ _ => 1) (fun _ _ => zero_le_one) (cell c i) (cell c j)
  unfold density
  refine ⟨div_nonneg (rect_nonneg hμ ha _ _) hd, ?_⟩
  rcases hd.eq_or_lt with h|h
  · rw [← h,div_zero]
    exact zero_le_one
  exact (div_le_one h).mpr (rect_mono hμ hb _ _)

theorem density_mul (hμ : ∀ x, 0 ≤ μ x) (ha : ∀ x y, 0 ≤ A x y)
    (hb : ∀ x y, A x y ≤ 1) (c : X → C) (i j : C) :
    density μ A c i j * rectangle μ (fun _ _ => 1) (cell c i) (cell c j) =
      rectangle μ A (cell c i) (cell c j) := by
  unfold density
  by_cases h : rectangle μ (fun _ _ => 1) (cell c i) (cell c j) = 0
  · have he := (rect_nonneg hμ ha (cell c i) (cell c j)).antisymm
      ((rect_mono hμ hb (cell c i) (cell c j)).trans h.le)
    rw [h,mul_zero]
    exact he
  exact div_mul_cancel₀ _ h

variable [Fintype C]

theorem rect_partition (μ : X → ℝ) (A : X → X → ℝ) (c : X → C) :
    (∑ i, ∑ j, rectangle μ A (cell c i) (cell c j)) = rectangle μ A univ univ := by
  unfold rectangle cell
  simp_rw [show ∀ i, (∑ j, ∑ x ∈ univ.filter (fun x => c x = i),
        ∑ y ∈ univ.filter (fun y => c y = j), μ x * μ y * A x y) =
      ∑ x ∈ univ.filter (fun x => c x = i), ∑ y, μ x * μ y * A x y from fun i => by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_fiberwise univ c (fun y => μ x * μ y * A x y)]
  exact sum_fiberwise univ c (fun x => ∑ y, μ x * μ y * A x y)

theorem rect_test (μ : X → ℝ) (A : X → X → ℝ) (c : X → C) (w : C → C → ℝ) :
    rectangle μ (fun x y => w (c x) (c y) * A x y) univ univ =
      ∑ i, ∑ j, w i j * rectangle μ A (cell c i) (cell c j) := by
  rw [← rect_partition _ _ c]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [rectangle,mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,mul_left_comm]

theorem project_test (hμ : ∀ x, 0 ≤ μ x) (ha : ∀ x y, 0 ≤ A x y)
    (hb : ∀ x y, A x y ≤ 1) (c : X → C) (w : C → C → ℝ) :
    rectangle μ (fun x y => w (c x) (c y) * step μ A c x y) univ univ =
      rectangle μ (fun x y => w (c x) (c y) * A x y) univ univ := by
  have he := rect_test μ (fun _ _ => 1) c (fun i j => w i j * density μ A c i j)
  simp only [mul_one,mul_assoc,density_mul hμ ha hb] at he
  rw [rect_test μ A c w]
  exact he

theorem project_total (hμ : ∀ x, 0 ≤ μ x) (ha : ∀ x y, 0 ≤ A x y)
    (hb : ∀ x y, A x y ≤ 1) (c : X → C) :
    rectangle μ (step μ A c) univ univ = rectangle μ A univ univ := by
  simpa only [one_mul] using project_test hμ ha hb c (fun _ _ => 1)

end Ramsey.CorePartition
