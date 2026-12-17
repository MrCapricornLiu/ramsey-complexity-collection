module
public import Ramsey.Triangular.Step
public import Ramsey.Triangular.WitnessGoal

/-! # Amortizing the rank loss on long intersections -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

/-- In a regular set, the exposed pairs in an intersection have both caps. -/
def cap (t k : ℕ) : ℝ := min (edges k) ((t:ℝ)^2/4)

theorem long_rank {r k t z : ℝ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hm : 1 ≤ t-k) (hs : 1 ≤ z) (hz : 17000*z ≤ k) :
    2*((r+1)/2) + (k-2)*r/256 + 64*r*(t-k)*z
      ≤ (((r+1)/2)-1/4)*(k-2)*(t-k) := by
  have ha : 2*(r+1)/2 ≤ r*(k-2)*(t-k)/64 := by
    have he : 128 ≤ k-2 := by linarith
    have hf : 128 ≤ (k-2)*(t-k) := by nlinarith
    linarith only [hr,mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ r)]
  have hb := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ r*(k-2) from mul_nonneg (by linarith) (by linarith))
  have hc := mul_le_mul_of_nonneg_left (show 1000*z ≤ k-2 by linarith)
    (show 0 ≤ r*(t-k) from mul_nonneg (by linarith) (by linarith))
  have hd := mul_nonneg (show 0 ≤ k-2 by linarith) (show 0 ≤ t-k by linarith)
  have he := mul_nonneg (show 0 ≤ r by linarith) hd
  linarith only [ha,hb,hc,hd,he]

theorem long_pairs {L k t z : ℝ} (hk : 2 ≤ k) (ht : 4096 ≤ t)
    (hkt : k ≤ t) (hs : 64 ≤ z) (hz : z^2=t) (hL : 64*L ≤ z)
    (hL' : 4096*L ≤ t) :
    (k-2)*4*L + min (k*(k-1)/2) (t^2/4)
      ≤ (k-2)*(t-k)/4 + k*(k-1)/2 := by
  rcases le_total z (t-k) with he|he
  · have hf := mul_le_mul_of_nonneg_left (show 16*L ≤ t-k by linarith)
      (sub_nonneg.mpr hk)
    linarith only [hf, min_le_left (k*(k-1)/2) (t^2/4)]
  have hk' : 7*t/8 ≤ k-1 := by nlinarith
  have hm := mul_le_mul (show 7*t/8 ≤ k by linarith) hk'
    (by linarith : 0 ≤ 7*t/8) (by linarith : 0 ≤ k)
  have hp := mul_le_mul_of_nonneg_left (show 4*L ≤ t/16 by linarith)
    (sub_nonneg.mpr hk)
  have hu := mul_le_mul_of_nonneg_right (show k-2 ≤ t by linarith)
    (show 0 ≤ t/16 by linarith)
  have hv := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hkt)
  linarith only [hm,hp,hu,hv,min_le_right (k*(k-1)/2) (t^2/4),sq_nonneg t]

namespace Scale
variable {t r n : ℕ} {D A : ℝ} (s : Scale t r n D A)
include s

theorem large {k : ℕ} (hk : 2 ≤ k) (hkt : k < t) (hs : ¬short t k) :
    change t n k + cap t k + ((r:ℝ) * edges k +
        64*r*((t:ℝ)-k)*Real.sqrt t) ≤ 2*loss t r A := by
  have hj : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (1:ℝ) ≤ (t:ℝ)-k := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+k ≤ t by omega)
  have h1 : 64 ≤ Real.sqrt t := by linarith [s.sqrt_ge,s.left]
  have h2 := long_rank s.rp hj hm (by linarith : 1 ≤ Real.sqrt t) (not_le.mp hs).le
  have h3 := long_pairs hj s.tr (by linarith) h1 (Real.sq_sqrt s.hp.le)
    s.sqrt_ge s.bits_lt
  have hl := mul_le_mul_of_nonneg_left s.log_low (sub_nonneg.mpr hj)
  have hm' : 0 ≤ loss t r A := le_trans (by positivity) s.lost
  unfold alpha at hl
  rw [change,cap,epoly]
  linarith only [h2,h3,hl,hm']

end Scale

end Ramsey.Triangular
