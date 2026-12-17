module
public import Ramsey.CoreRates.Atom

/-! # Simultaneous posterior tests fail with vanishing total mass -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreRates

open CoreMix CoreFlow CoreLocal
open CoreDrawScale (tol)
open ReserveJanson (polynomial_decay bucketSize cutoff fullSize largeError localFloor)
open scoped Topology

open Rates
variable {b : Rates} {m : ℕ} {u v c : ℝ}

theorem short_failure (h : Good b) :
    Tendsto (fun m : ℕ => (b.short m).failure (3*m) (2*rate b.a m)
      ((3*m:ℕ) * rate (b.σ/4) m)) atTop (𝓝 0) := by
  have he : b.σ/4+(b.a+ -2*b.σ) < 0 := by linarith only [h.gap.2,h.small.1]
  apply (polynomial_decay 18 2 he).congr'
  filter_upwards with m
  simp only [Test.failure,short,Nat.cast_mul,Nat.cast_ofNat,rate,
    add_mul,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  ring

theorem all_failure (h : Good b) :
    Tendsto (fun m : ℕ => (b.all m).failure (3*m) (2*rate b.a m)
      ((3*m:ℕ) * (2:ℝ)^(3*m))) atTop (𝓝 0) := by
  let t := b.r+1
  have he : (3:ℝ) + (b.a+ -2*b.a)*(t:ℝ) < 0 := by
    unfold t
    push_cast
    linarith only [h.repeatBound]
  apply (polynomial_decay (3*6^t) (1+t) he).congr'
  filter_upwards with m
  have ht : (2:ℝ)^(3*m) = rate 3 m := by
    rw [rate,← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
  have h₁ : ((3*m:ℕ):ℝ) * (2 * rate b.a m * rate (-2*b.a) m) =
      6*m*rate (b.a+ -2*b.a) m := by
    rw [← rate_mul]
    push_cast
    ring
  change _ * rate _ m = ((3*m:ℕ):ℝ) * (2:ℝ)^(3*m) *
    (((3*m:ℕ):ℝ) * (2*rate b.a m * rate (-2*b.a) m))^t
  rw [ht,h₁,mul_pow (6*(m:ℝ)),mul_pow (6:ℝ),rate_pow,← rate_mul,pow_add,pow_one]
  push_cast
  ring

theorem use_init (h : Good b) (j : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^j * (b.budget m).init) atTop (𝓝 0) := by
  have he : -(b.a/32) < 0 := by linarith only [h.small.1]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (polynomial_decay 1 j he)
  · filter_upwards [init_small h] with m hm
    exact mul_nonneg (by positivity) hm.1
  filter_upwards [init_small h] with m hm
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left hm.2 (by positivity)

theorem init_limit (h : Good b) :
    Tendsto (fun m => (b.budget m).init) atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using use_init h 0

end Ramsey.CoreRates
