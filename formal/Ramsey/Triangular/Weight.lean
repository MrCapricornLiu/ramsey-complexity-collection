module
public import Ramsey.Triangular.LongStep

/-! # The quadratic weight pays for short exposed intersections -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

theorem sigma_left {r : ℝ} (hr : 2 ≤ r) :
    r/2 + r^2/64 ≤ (17/36)*((r+1)/2)^2 := by nlinarith

theorem sigma_pay {r k z X : ℝ} (hr : 2 ≤ r) (hk : 0 ≤ k)
    (hx : 0 ≤ X) (hz : (r+1)/2*k-X*r ≤ z) :
    k^2/2 + r*k^2/64 - X*r*k ≤ 17/36*z^2/r := by
  have hp : 0 < r := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (sigma_left hr) (sq_nonneg k)
  have h₂ := mul_le_mul_of_nonneg_left hz (show 0 ≤ (r+1)*k by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (show (17:ℝ)/36 * (r+1) ≤ r by linarith)
    (show 0 ≤ X*r*k by positivity)
  rw [le_div_iff₀ hp]
  linarith only [h₁,h₂,h₃,sq_nonneg (z-(r+1)/2*k)]

theorem linear_cost {k r L X A : ℝ} (hk : 0 ≤ k) (hr : 1 ≤ r)
    (hl : 1 ≤ L) (hx : 1 ≤ X) (ha : 10000*X^2 ≤ A) :
    4*(k-2)*L + 20*r*k*L + X*r*k - r*k^2/64 ≤ A*r*L^2 := by
  have hp : 0 ≤ r := by linarith
  have hq : 0 ≤ L := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hr (show 0 ≤ k*L by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hx (show 0 ≤ r*k*L by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hl (show 0 ≤ X*r*k by
    have : 0 < X := by linarith
    positivity)
  have h₄ := mul_le_mul_of_nonneg_right ha (show 0 ≤ r*L^2 by positivity)
  have h₅ := mul_nonneg hp (sq_nonneg (k-800*X*L))
  linarith only [h₁,h₂,h₃,h₄,h₅,hq]

namespace Scale
variable {t r n : ℕ} {D A : ℝ} (s : Scale t r n D A)
include s

theorem short_deficit {k : ℕ} (hk : 2 ≤ k) (hs : short t k)
    (z : ℝ) (hm : 0 < change t n k + cap t k +
      (t*z + D*r*((k:ℝ)^2+(bits t)^2))) :
    alpha r * k - margin D * r ≤ z := by
  have ht := s.hp
  have hq := s.rp
  have hd := s.d
  have hl := s.left
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (k:ℝ)^2 ≤ 289000000*t := by
    have hw := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
    rw [mul_pow,Real.sq_sqrt ht.le] at hw
    linarith only [hw]
  have h₂ := mul_le_mul_of_nonneg_right hq ht.le
  have h₃ := mul_le_mul_of_nonneg_left s.log_base (sub_nonneg.mpr hk')
  have h₄ : cap t k ≤ (k:ℝ)^2/2 := by
    apply le_trans (min_le_left _ _)
    rw [epoly]
    linarith
  have h₅ := mul_le_mul_of_nonneg_left
    (show (k:ℝ)^2+(bits t)^2 ≤ 289000001*t by linarith only [h₁,s.time,sq_nonneg (bits t)])
    (show 0 ≤ D*r by positivity)
  rw [←mul_le_mul_iff_right₀ ht]
  have h₆ := mul_le_mul_of_nonneg_right s.alpha_hi ht.le
  have h₇ : 0 ≤ D*r*t := by positivity
  unfold margin
  unfold change at hm
  linarith only [hm,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hl,s.time,sq_nonneg ((k:ℝ)-bits t),ht]

theorem short_cost {k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hs : short t k)
    (z : ℝ) (hm : 0 < change t n k + cap t k +
      (t*z + D*r*((k:ℝ)^2+(bits t)^2))) :
    change t n k + cap t k + (((k:ℝ)-2)*Real.logb 2 n + loss t r A +
      (20:ℝ)*r*k*bits t - 17/36*z^2/r) ≤ 2*loss t r A := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := sigma_pay (show (2:ℝ) ≤ r by exact_mod_cast hr) (Nat.cast_nonneg k)
    (show 0 ≤ margin D by linarith [s.high]) (s.short_deficit hk hs z hm)
  have h₂ := linear_cost (Nat.cast_nonneg k) s.rp s.left s.high s.big
  have h₃ := min_le_left (edges k) ((t:ℝ)^2/4)
  rw [epoly] at h₃
  rw [change,cap,epoly,loss]
  linarith only [h₁,h₂,h₃,hk']

end Scale

end Ramsey.Triangular
