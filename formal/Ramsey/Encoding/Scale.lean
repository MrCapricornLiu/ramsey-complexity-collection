module
public import Ramsey.Encoding.Risk

@[expose] public section

/-! # Coefficients valid for all encodings separately at each position -/

noncomputable section
open scoped BigOperators Classical
open BinaryRamsey
namespace Ramsey.Encoding
open Parity (editT)

variable {m b a : ℕ} {δ : ℝ}

theorem affine_exponent (hδ : 0 < δ) (hm : 1 ≤ m) (hb : 512 ≤ b)
    (hs : δ * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2) :
    (δ / 4096) ^ 2 / 64 * (m : ℝ) ^ 2 ≤
      (editT b : ℝ) ^ 2 / (16 * (3 * (m : ℝ) ^ 2 + 1)) := by
  have h : b ^ 2 ≤ 4096 * editT b := by
    have hbig : 4096 ≤ b ^ 2 := by nlinarith
    unfold editT
    omega
  have ht : δ / 4096 * (m : ℝ) ^ 2 ≤ (editT b : ℝ) := by
    have hr : (b : ℝ) ^ 2 ≤ 4096 * (editT b : ℝ) := by exact_mod_cast h
    linarith only [hs, hr]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (δ / 4096) ^ 2 / 64 * (m : ℝ) ^ 2 * (16 * (4 * (m : ℝ) ^ 2)) := by
      have hone : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
      gcongr
      linarith
    _ = (δ / 4096 * (m : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht 2

theorem wide_exponent
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha : 1 ≤ a) (ha' : a ≤ m)
    (hb : 512 ≤ b) (hm : 8 * b ≤ m) (hk : 2 ^ 73 * m ≤ b ^ 2)
    (hs : δ * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2) :
    let t := b^2/(2^70*a)
    let z := δ/2^76
    2*m+1 ≤ 2*(t*a) ∧ 6*(t*a) < threshold b ∧
      2^64*(t*a) ≤ 3*m*b ∧ 0 < z ∧ z ≤ 1/4 ∧
      8*z*(3*(m:ℝ)^2+1) ≤ ↑(t*a) ∧
      ((δ / 2^76)^a * δ / (2^72 * (a:ℝ)) * (m:ℝ)^2) ≤ z^a*t/2 := by
  intro t z
  have hlt : b ^ 2 < 2 ^ 70 * (t * a) + 2 ^ 70 * a := by
    rw [Nat.mul_left_comm]
    exact Nat.lt_div_mul_add (by positivity)
  have hlo : b ^ 2 ≤ 2 ^ 71 * (t * a) := by omega
  have hhi : 2 ^ 70 * (t * a) ≤ b ^ 2 := by
    rw [Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have hdeg : 2 * m + 1 ≤ 2 * (t * a) := by omega
  have hth : 6 * (t * a) < threshold b := by
    have := suffix_degree hb
    omega
  have hj : 2 ^ 64 * (t * a) ≤ 3 * m * b := by
    have hsq : b ^ 2 ≤ 3 * m * b := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 / 4 := by unfold z; linarith only [hδ']
  have hr : δ * (m : ℝ) ^ 2 ≤ 2 ^ 71 * (↑(t * a) : ℝ) :=
    hs.trans (by exact_mod_cast hlo)
  have ht : 8 * z * (3 * (m : ℝ) ^ 2 + 1) ≤ ↑(t * a) := by
    have hone : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast ha.trans ha')
    unfold z
    linarith only [hr, mul_le_mul_of_nonneg_left hone hδ.le]
  refine ⟨hdeg,hth,hj,hz,hz',ht,?_⟩
  change z ^ a * δ / (2 ^ 72 * (a : ℝ)) * (m : ℝ) ^ 2 ≤ z ^ a * t / 2
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Nat.cast_mul] at hr
  linarith only [mul_le_mul_of_nonneg_left hr (pow_nonneg hz.le a)]

end Ramsey.Encoding
