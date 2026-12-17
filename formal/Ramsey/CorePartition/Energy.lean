module
public import Ramsey.CorePartition.Averages

/-! # Energy identities for a refinement, including tests on a cut -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition


variable {X C : Type} {μ : X → ℝ} {A : X → X → ℝ}

def split (c : X → C) (S T : Finset X) (x : X) : C × Bool × Bool :=
  (c x, decide (x ∈ S), decide (x ∈ T))

def gate (w : C → C → ℝ) (i j : C × Bool × Bool) : ℝ :=
  if i.2.1 ∧ j.2.2 then w i.1 j.1 else 0

theorem gate_bound {w : C → C → ℝ} (hw : ∀ i j, |w i j| ≤ 1) (i j : C × Bool × Bool) :
    |gate w i j| ≤ 1 := by
  unfold gate
  split_ifs
  · apply hw
  simp

variable [Fintype X]

theorem rect_gate (μ : X → ℝ) (A : X → X → ℝ) (c : X → C) (w : C → C → ℝ)
    (S T : Finset X) :
    rectangle μ (fun x y => gate w (split c S T x) (split c S T y) * A x y) univ univ =
      rectangle μ (fun x y => w (c x) (c y) * A x y) S T := by
  have hS : univ.filter (fun x => x ∈ S) = S := by ext x; simp
  have hT : univ.filter (fun x => x ∈ T) = T := by ext x; simp
  unfold rectangle
  conv_rhs => rw [← hS,← hT]
  simp only [sum_filter,gate,split,decide_eq_true_eq]
  refine sum_congr rfl fun x hx => ?_
  by_cases h : x ∈ S
  · simp [h,ite_mul,mul_ite]
  simp [h]

def energy (μ : X → ℝ) (A : X → X → ℝ) (c : X → C) : ℝ :=
  rectangle μ (fun x y => step μ A c x y ^ 2) univ univ

theorem energy_bounds (hμ : ∀ x, 0 ≤ μ x) (hm : (∑ x, μ x) = 1)
    (ha : ∀ x y, 0 ≤ A x y) (hb : ∀ x y, A x y ≤ 1) (c : X → C) :
    0 ≤ energy μ A c ∧ energy μ A c ≤ 1 := by
  refine ⟨rect_nonneg hμ (fun _ _ => sq_nonneg _) _ _, ?_⟩
  refine (rect_mono hμ (B := fun _ _ => 1) (fun x y => ?_) univ univ).trans ?_
  · obtain ⟨hl,hu⟩ := density_bounds hμ ha hb c (c x) (c y)
    exact (pow_le_one₀ hl hu)
  rw [rect_const,hm,one_mul,one_mul]

variable [Fintype C]

theorem energy_diff (hμ : ∀ x, 0 ≤ μ x) (ha : ∀ x y, 0 ≤ A x y)
    (hb : ∀ x y, A x y ≤ 1) (c : X → C) (S T : Finset X) :
    rectangle μ (fun x y => (step μ A (split c S T) x y - step μ A c x y)^2) univ univ =
      energy μ A (split c S T) - energy μ A c := by
  have he : rectangle μ (fun x y => step μ A c x y * step μ A (split c S T) x y)
      univ univ = energy μ A c := by
    have h₁ := project_test hμ ha hb (split c S T)
      (fun i j => density μ A c i.1 j.1)
    have h₂ := project_test hμ ha hb c (density μ A c)
    unfold energy
    simp only [sq]
    exact h₁.trans h₂.symm
  calc
    _ = energy μ A (split c S T) -
        2 * rectangle μ (fun x y => step μ A c x y * step μ A (split c S T) x y)
          univ univ + energy μ A c := by
      simp only [energy,rectangle,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    _ = _ := by rw [he]; ring

theorem error_project (hμ : ∀ x, 0 ≤ μ x) (ha : ∀ x y, 0 ≤ A x y)
    (hb : ∀ x y, A x y ≤ 1) (c : X → C) (S T : Finset X) (w : C → C → ℝ) :
    rectangle μ (fun x y => w (c x) (c y) * (A x y - step μ A c x y)) S T =
      rectangle μ (fun x y => gate w (split c S T x) (split c S T y) *
        (step μ A (split c S T) x y - step μ A c x y)) univ univ := by
  rw [← rect_gate μ (fun x y => A x y - step μ A c x y) c w S T]
  simp only [mul_sub,rect_sub]
  rw [project_test hμ ha hb (split c S T) (gate w)]

end Ramsey.CorePartition
