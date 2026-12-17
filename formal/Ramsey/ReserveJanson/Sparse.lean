module
public import Ramsey.ReserveJanson.Bucket

/-! # Integer bucket widths and the cost of a sparse family -/

@[expose] public section
noncomputable section
open Finset Function Filter
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem bucket_size : BucketSizeGoal := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)).eventually_le_const
    (show (0 : ℝ) < 1 / 3 by norm_num)
  filter_upwards [eventually_ge_atTop 1, h] with m hm hh
  have h₁ : 3 * m ≤ 2 ^ m := by
    have h₂ : (0 : ℝ) < 2 ^ m := by positivity
    rw [pow_one, div_le_div_iff₀ h₂ (by norm_num), one_mul, mul_comm] at hh
    exact_mod_cast hh
  have h₃ : 0 < 3 * m := by omega
  have hq : 0 < bucketSize m := Nat.div_pos h₁ h₃
  have h₄ : 2 ^ m ≤ 6 * m * bucketSize m := calc
    _ ≤ 3 * m * (bucketSize m + 1) := (Nat.lt_mul_div_succ _ h₃).le
    _ ≤ 3 * m * (bucketSize m + bucketSize m) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  exact ⟨hq, Nat.mul_div_le _ _, h₄, by rwa [mul_comm m]⟩

theorem denominator {N ε t : ℝ} (ht : 0 ≤ t) (he : 0 < ε) (hn : 1 < N) (hl : 4 / ε ≤ N) :
    (1 - ε) * t * N^2 / (N * (N - 1)) ≤ (1 - 3*ε/4) * t := by
  have h : (1 - ε) * N ≤ (1 - 3*ε/4) * (N - 1) := by
    rw [div_le_iff₀ he] at hl
    linarith
  apply (div_le_iff₀ (by positivity : 0 < N * (N - 1))).mpr
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ t * N by positivity) using 1 <;> ring

theorem sparse : SparseGoal := by
  intro ε he
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually_ge_atTop
    (4 / ε)
  filter_upwards [eventually_ge_atTop 1, h] with m hm hl
  intro V _ _ q R hv hq hk hR
  have hn : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (show 0 < 2 by decide) hm
  obtain ⟨e, hi, hb⟩ := bucket R hv hq hn hk
  push_cast at hb
  have hN : (1 : ℝ) < 2 ^ m := by exact_mod_cast hn
  refine ⟨e, hi, hb.trans ?_⟩
  exact (div_le_div_of_nonneg_right hR (by positivity)).trans
    (denominator (sq_nonneg _) he hN hl)

end Ramsey.ReserveJanson
