module
public import Ramsey.Exposure.Scale

/-! # Budget for all previously sampled vertices in a witness -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n j y : ℕ} {b u : ℝ}

/-- Threshold on every surviving nonempty set of short size. -/
def first (t r n j : ℕ) (b : ℝ) :=
  (n:ℝ)^(j-1) * two (b/4) * (t:ℝ)^(20*r*j)

/-- Threshold for an ordinary short overlap. -/
def second (t r n k : ℕ) (b : ℝ) :=
  (n:ℝ)^(k-2) * two b * (t:ℝ)^(20*r*k)

/-- Bound for the old part before revealing any fresh labels. -/
def old (n k : ℕ) (b : ℝ) := (n:ℝ)^(k-2) * two (b/2)

theorem allowance (p : Setup t r n b) (hy : 2 ≤ y) (hk : short t (j+y))
    (hu : 8*u ≤ (r:ℝ)*y) (hex : j = 0 → y = 2 → 8*t*u ≤ b) :
    (t:ℝ)*u + y * overhead t r (j+y) + b/4 + bits t * ((20*r*j:ℕ):ℝ) ≤
      (49/100*(r:ℝ)*t)*((j+y-2-(j-1):ℕ):ℝ) + b/2 := by
  by_cases h : j = 0 ∧ y = 2
  · obtain ⟨rfl,rfl⟩ := h
    norm_num
    linarith only [hex rfl rfl,p.two_fee]
  have e : y ≤ 3*(j+y-2-(j-1)) := by omega
  have h₁ := mul_le_mul_of_nonneg_left hu p.tpos.le
  have h₂ := mul_le_mul_of_nonneg_left (p.charge hk (by omega)) (Nat.cast_nonneg (α:=ℝ) y)
  have h₃ : bits t * ((20*r*j:ℕ):ℝ) ≤ y * (bits t * ((20*r*(j+y):ℕ):ℝ)) := by
    have hc := bits_nn t
    exact (mul_le_mul_of_nonneg_left (show ((20*r*j:ℕ):ℝ) ≤ ((20*r*(j+y):ℕ):ℝ)
      by exact_mod_cast Nat.mul_le_mul_left (20*r) (Nat.le_add_right _ _)) hc).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ y by omega)))
  have h₄ := mul_le_mul_of_nonneg_left
    (show (y:ℝ) ≤ 3*((j+y-2-(j-1):ℕ):ℝ) by exact_mod_cast e)
    (show 0 ≤ (r:ℝ)*t by positivity)
  have h₅ : 0 ≤ (r:ℝ)*t*y := by positivity
  linarith only [p.bpos,h₁,h₂,h₃,h₄,h₅]

theorem spend (p : Setup t r n b) (hy : 2 ≤ y) (hk : short t (j+y))
    (hu : 8*u ≤ (r:ℝ)*y) (hex : j = 0 → y = 2 → 8*t*u ≤ b) :
    two (t*u + y*overhead t r (j+y)) * first t r n j b ≤ old n (j+y) b := by
  let z := j+y-2-(j-1)
  have he : j+y-2 = j-1+z := by unfold z; omega
  have hd : two ((49/100*(r:ℝ)*t)*z) ≤ (n:ℝ)^z := by
    rw [two_mul_nat]
    exact pow_le_pow_left₀ (nn _) p.density _
  calc
    _ ≤ (n:ℝ)^(j-1) * two (t*u + y*overhead t r (j+y) + b/4 + bits t * ((20*r*j:ℕ):ℝ)) := by
      unfold first
      rw [two_add (_ + b/4),two_add _ (b/4)]
      calc
        _ = ((n:ℝ)^(j-1) * (two (t*u + y*overhead t r (j+y)) * two (b/4))) *
            (t:ℝ)^(20*r*j) := by ring
        _ ≤ _ := by
          rw [← mul_assoc _ _ (two (bits t * ((20*r*j:ℕ):ℝ)))]
          exact mul_le_mul_of_nonneg_left (tp_le _ _) (mul_nonneg (by positivity)
            (mul_nonneg (nn _) (nn _)))
    _ ≤ (n:ℝ)^(j-1) * two ((49/100*(r:ℝ)*t)*z + b/2) :=
      mul_le_mul_of_nonneg_left (mono (allowance p hy hk hu hex)) (by positivity)
    _ ≤ _ := by
      unfold old
      rw [he,pow_add,two_add _ (b/2),mul_assoc _ _ (two (b/2))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (nn _)) (by positivity)

end Ramsey.Exposure
