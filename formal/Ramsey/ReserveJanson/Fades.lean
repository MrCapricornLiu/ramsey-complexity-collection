module
public import Ramsey.ReserveJanson.Growth
public import Ramsey.ReserveJanson.Result

/-! # The union bound after paying for the headers and stored cells -/

@[expose] public section
noncomputable section
open Filter Real
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

private theorem header_size (m : ℕ) (hm : 1 ≤ m) :
    (↑(2 ^ m * (2 * m + 1) + 2 * (3 * m) ^ 2 + 1 : ℕ) : ℝ) ≤
      22 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) ^ 2 := by nlinarith
  have h₂ : 2 * (3 * (m : ℝ)) ^ 2 + 1 ≤ 19 * (m : ℝ) ^ 2 := by nlinarith
  have hpow : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (2 : ℝ) ^ m by positivity),
    h₂.trans (le_mul_of_one_le_right (by positivity) hpow)]

private theorem cells_size {m k q L : ℕ} {ζ : ℝ}
    (hq : k * q ≤ 2 ^ m) (hL : (2 : ℝ) ^ (ζ * (m : ℝ)) ≤ L) :
    (↑(k ^ 2 * (q ^ 2 / L) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 - ζ) * (m : ℝ)) := by
  have hq' : (k : ℝ) * q ≤ (2 : ℝ) ^ m := by exact_mod_cast hq
  calc
    _ ≤ (k : ℝ) ^ 2 * ((q : ℝ) ^ 2 / L) := by
      rw [Nat.cast_mul, Nat.cast_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Nat.cast_pow]
      exact Nat.cast_div_le
    _ = ((k : ℝ) * q) ^ 2 / L := by rw [mul_pow, mul_div_assoc]
    _ ≤ ((2 : ℝ) ^ m) ^ 2 / ((2 : ℝ) ^ (ζ * (m : ℝ))) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hq' _) (by positivity) hL
    _ = _ := by
      rw [← rpow_natCast (2 : ℝ) m, ← rpow_two, ← rpow_mul (by norm_num),
        ← rpow_sub (by norm_num)]
      congr 1
      ring

theorem bit_cost {m q L : ℕ} {ζ : ℝ} (hm : 1 ≤ m)
    (hq : 3 * m * q ≤ 2 ^ m) (hL : (2 : ℝ) ^ (ζ * (m : ℝ)) ≤ L) :
    (bitCount m (3 * m) q L : ℝ) * tolerance m ζ ≤
      22 * (m : ℝ) ^ 2 * (2 : ℝ) ^ ((-1 + ζ / 3) * (m : ℝ)) +
      (2 : ℝ) ^ ((-2 * ζ / 3) * (m : ℝ)) := by
  rw [bitCount, Nat.cast_add, tolerance]
  refine (mul_le_mul_of_nonneg_right (add_le_add (header_size m hm)
    (cells_size hq hL)) (by positivity)).trans_eq ?_
  rw [add_mul, mul_assoc (22 * (m : ℝ) ^ 2), ← rpow_natCast (2 : ℝ) m,
    ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
  rw [show (m : ℝ) + (-2 + ζ / 3) * m = (-1 + ζ / 3) * m by ring,
    show (2 - ζ) * (m : ℝ) + (-2 + ζ / 3) * m = (-2 * ζ / 3) * m by ring]

theorem fades : FadesGoal := by
  intro ζ q L hz hz' hq
  have hD : Tendsto (fun m => tolerance m ζ) atTop (nhds 0) := by
    simpa only [tolerance, pow_zero, one_mul] using
      polynomial_decay 1 0 (show -2 + ζ / 3 < 0 by linarith)
  apply decay _ _ (Eventually.of_forall fun m => by unfold tolerance; positivity) hD
  have h₁ := polynomial_decay 22 2 (show -1 + ζ / 3 < 0 by linarith)
  have h₂ := polynomial_decay 1 0 (show -2 * ζ / 3 < 0 by linarith)
  have hlim := h₁.add h₂
  simp only [pow_zero, one_mul, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun m => by unfold tolerance; positivity
  filter_upwards [eventually_ge_atTop 1, hq] with m hm h
  exact bit_cost hm h.1 h.2

end Ramsey.ReserveJanson
