module
public import Ramsey.LayerRank.Fold

/-! # Single-layer exponential moments -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} [LinearOrder I] [Fintype I] {t : ℕ} {S : Finset I}

theorem cost_defect {t z : ℕ} (ht : 1 ≤ t) (hz : z ≤ t) (L : ℝ) :
    cost (t-1) 0 0 L t (t-z) =
      edges t + (z:ℝ)^2/2 - (3/2 + L) * z := by
  rw [cost, edges_eq, edges_eq, Nat.cast_sub ht, Nat.cast_sub hz]
  push_cast
  ring

theorem mass_tilt (ht : 4 ≤ t) (z : ℕ) (hz : z ≤ t) :
    edges t + (17/36:ℝ) * (z:ℝ)^2 ≤
      cost (t-1) 0 0 (bits t + 1) t (t-z) + 144 * (bits t)^2 := by
  rw [cost_defect (by omega) hz]
  have h₁ := bits_ge (show 2 ≤ t by omega)
  have he : 3/2 + (bits t + 1) ≤ 4 * bits t := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg z),
    sq_nonneg ((z:ℝ) - 72 * bits t)]

theorem tail_tilt (ht : 4 ≤ t) (z : ℕ) (hz : z ≤ t) :
    edges t + (1/4:ℝ) * (z:ℝ)^2 ≤ cost (t-1) 0 0 0 t (t-z) + 3 := by
  rw [cost_defect (by omega) hz]
  nlinarith only [sq_nonneg ((z:ℝ) - 3)]

theorem two_sq : two 2 = 4 := by norm_num [two]

theorem mass_moment (ht : 4 ≤ t) (hS : S.card = t) :
    (𝔼 x : World I (t-1), mark (clean x S) *
      two (edges t + (17/36:ℝ) * (defect x S : ℝ)^2)) ≤ two (256 * (bits t)^2) := by
  have hh : 0 < t-1 := by omega
  have he := tilt hh S (bits t + 1) (17/36) (144 * (bits t)^2)
    (by rw [hS]; exact mass_tilt ht)
  rw [hS] at he
  have hb := bits_ge (show 2 ≤ t by omega)
  have hp : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hc : (t:ℝ)+1 ≤ two (bits t+1) := by
    rw [two_add, two_one]
    linarith [pow_bits t]
  have hr : rate (t-1) (bits t+1)^t ≤ two 2 := by
    rw [two_sq]
    exact rate_power ht le_rfl
  refine he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hc hr (pow_nonneg (rate_pos hh _).le _) (two_nn _)) (two_nn _)).trans ?_)
  rw [← two_add, ← two_add]
  exact two_mono (by nlinarith [sq_nonneg (bits t-1)])

theorem tail_moment (ht : 4 ≤ t) (hS : S.card = t) :
    (𝔼 x : World I (t-1), mark (clean x S) *
      two (edges t + (1/4:ℝ) * (defect x S : ℝ)^2)) ≤ two (4 * t) := by
  have hh : 0 < t-1 := by omega
  have he := tilt hh S 0 (1/4) 3 (by rw [hS]; exact tail_tilt ht)
  rw [hS] at he
  have hc : (t:ℝ)+1 ≤ two t := by
    rw [two_nat]
    exact_mod_cast (show t+1 ≤ 2^t from Nat.lt_two_pow_self)
  have hr : rate (t-1) 0 ^ t ≤ two (2 * t) := by
    rw [← two_pow, two_sq]
    apply pow_le_pow_left₀ (rate_pos hh 0).le
    rw [rate, neg_zero, two_zero]
    linarith [adjust_le hh]
  refine he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hc hr (pow_nonneg (rate_pos hh _).le _) (two_nn _)) (two_nn _)).trans ?_)
  rw [← two_add, ← two_add]
  have hp : (4:ℝ) ≤ t := by exact_mod_cast ht
  exact two_mono (by linarith)

end Ramsey.LayerRank
