module
public import Ramsey.Mass.Mean

@[expose] public section

/-! # Clipping and losses against column tests -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

variable {V : Type} [Fintype V] {D : V → V → Prop} {B δ : ℝ}

theorem Patch.wbox (A : Patch D δ) (x : V) : Box (A.W x) 2 := by
  intro y
  have h := A.hi x y
  rw [A.eqn]
  constructor
  · linarith [A.lo x y]
  · have hp : 0 ≤ flag (D x y) := by unfold flag; split <;> norm_num
    linarith

theorem Patch.rbox (A : Patch D δ) (x y : V) : 0 ≤ A.R x y ∧ A.R x y ≤ 1 := by
  refine ⟨A.lo x y,(A.hi x y).trans ?_⟩
  unfold flag
  split <;> norm_num

theorem Patch.kill (A : Patch D δ) {x y : V} (h : D x y) : A.W x y = 0 := by
  have ht : A.R x y ≤ 0 := by simpa [flag,h] using A.hi x y
  rw [A.eqn, le_antisymm ht (A.lo _ _)]
  simp [flag,h]

theorem Patch.sq (A : Patch D δ) (x y : V) :
    A.W x y ^ 2 ≤ A.W x y + 2*A.R x y := by
  have h₁ : A.W x y - 1 ≤ A.R x y := by
    rw [A.eqn]
    unfold flag
    split <;> linarith
  linarith [mul_le_mul_of_nonneg_left h₁ (A.wbox x y).1, mul_le_mul_of_nonneg_right
    (A.wbox x y).2 (A.lo x y)]

def step (B : ℝ) (w : V → ℝ) (A : Patch D δ) (x y : V) :=
  min B (w y * A.W x y)

def diff (f : V → ℝ) (A : Patch D δ) (x : V) :=
  𝔼 y, f y * (A.W x y-1)

def excess (w f : V → ℝ) : ℝ :=
  max ((𝔼 y, w y*f y) - 𝔼 y, f y) 0

def missed (w : V → ℝ) : ℝ := max (3/4 - 𝔼 y, w y) 0

variable {v w f : V → ℝ}

theorem step_box (hB : 0 ≤ B) (hw : Box w B) (A : Patch D δ) (x : V) :
    Box (step B w A x) B := fun y =>
  ⟨le_min hB (mul_nonneg (hw y).1 (A.wbox x y).1),min_le_left _ _⟩

theorem step_pos (A : Patch D δ) {x y : V} (h : 0 < step B w A x y) :
    0 < w y ∧ ¬D x y := by
  have h' := h.trans_le (min_le_right _ _)
  refine ⟨pos_of_mul_pos_left h' (A.wbox x y).1,fun hd => ?_⟩
  rw [A.kill hd,mul_zero] at h'
  exact lt_irrefl _ h'

theorem excess_shift (A : Patch D δ) (hf : ∀ y, 0 ≤ f y) (x : V) :
    excess (step B w A x) f ≤ excess w f + |diff (fun y => w y*f y) A x| := by
  have h₁ (y : V) : step B w A x y * f y ≤ w y*f y + w y*f y * (A.W x y-1) := by
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hf y)) ?_
    exact le_of_eq (by ring)
  have h₂ := expect_le_expect (s:=univ) fun y _ => h₁ y
  rw [expect_add_distrib] at h₂
  unfold excess diff
  apply max_le
  · exact le_trans (by linarith only [h₂] :
      (𝔼 y, step B w A x y * f y) - (𝔼 y, f y) ≤
      ((𝔼 y, w y * f y) - (𝔼 y, f y)) + (𝔼 y, w y*f y * (A.W x y-1)))
      (add_le_add (le_max_left _ _) (le_abs_self _))
  · exact add_nonneg (le_max_right _ _) (abs_nonneg _)

theorem av_excess_shift (a : Draw v) (hB : 0 ≤ B) (hv : Box v B) (hw : Box w B)
    (A : Patch D δ) (hf : Box f 1) :
    av a (fun x => excess (step B w A x) f) ≤ excess w f + 2*B^2*δ := by
  have h : Box (fun y => w y * f y) B := fun y =>
    ⟨mul_nonneg (hw y).1 (hf y).1,
      (mul_le_of_le_one_right (hw y).1 (hf y).2).trans (hw y).2⟩
  refine (av_mono a (fun x => excess_shift A (fun y => (hf y).1) x)).trans ?_
  rw [av_add,av_const]
  exact add_le_add_right ((av_cut a hB hv A.cut hB h).trans (le_of_eq (by ring))) _

end Ramsey.Mass
