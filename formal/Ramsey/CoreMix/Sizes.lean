module
public import Ramsey.CoreMix.RegimeGoal
public import Ramsey.CoreMix.Start

/-! # Integer rounding of equal pieces and the two size guarantees -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Index Token Tuple Forbidden bucketSize)
variable {m q L M : ℕ} {d a : ℝ} {f : Front}
  {T : Fin (3*m) → Finset (Fin q)} {K : Fin (3*m) → Finset (Index (3*m))}
  {i : Fin (3*m)}

theorem full_piece {x y : ℕ} (h : y ≤ x) (hy : 0 < y) : x ≤ 2 * y * (x/y) := by
  have h₁ := Nat.lt_mul_div_succ x hy
  have h₂ : y ≤ y * (x / y) := Nat.le_mul_of_pos_right y (Nat.div_pos h hy)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  rw [mul_assoc]
  omega

theorem big_enough (r : Regime m q L M f d a) (h : q ≤ 2 * m^2 * (T i).card) :
    4 * (L:ℝ)^(M^2) * f.floor ≤ (T i).card := by
  have hm := r.positive.1
  have he : (q:ℝ) ≤ 2 * (m:ℝ)^2 * (T i).card := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*(m:ℝ)^2)
  linarith only [he,r.space]

theorem fits_group (r : Regime m q L M f d a) (h : q ≤ 2 * m^2 * (T i).card) :
    L^(M^2) ≤ (T i).card := by
  have hp := le_mul_of_one_le_right (by positivity : 0 ≤ 4*(L:ℝ)^(M^2)) r.ample
  have he : (L:ℝ)^(M^2) ≤ (T i).card :=
    (by linarith only [big_enough r h,hp,show 0 ≤ (L:ℝ)^(M^2) by positivity])
  exact_mod_cast he

theorem price_piece (r : Regime m q L M f d a) (h : q ≤ 2 * m^2 * (T i).card)
    (hk : (K i).card ≤ M^2) :
    ((T i).card:ℝ) ≤ 4*(L:ℝ)^(K i).card * ((1-f.χ) * width T K L i) := by
  have hL := r.positive.2.2
  have hx := (pow_le_pow_right₀ hL hk).trans (fits_group r h)
  have he : ((T i).card:ℝ) ≤ 2*(L:ℝ)^(K i).card * width T K L i := by
    unfold width
    exact_mod_cast full_piece hx (by positivity)
  have hχ : f.χ ≤ 1/2 := r.valid.room.2.2.2.1
  have hc := mul_le_mul_of_nonneg_right hχ
    (by positivity : 0 ≤ (L:ℝ)^(K i).card * width T K L i)
  linarith only [he,hc]

theorem sizes (r : Regime m q L M f d a) (h : ∀ i, q ≤ 2 * m^2 * (T i).card)
    (hk : ∀ i, (K i).card ≤ M^2) : Large f T K L := by
  have hL := r.positive.2.2
  constructor
  · intro i
    have hx := pow_le_pow_right₀ (show (1:ℝ) ≤ L by exact_mod_cast hL) (hk i)
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<4*(L:ℝ)^(K i).card)
    linarith only [mul_le_mul_of_nonneg_right hx r.valid.pos.le,
      big_enough r (h i),price_piece r (h i) (hk i)]
  intro i
  have hm := r.positive.1
  have he : (q:ℝ) ≤ 2*(m:ℝ)^2 * (T i).card := by exact_mod_cast h i
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<8*(m:ℝ)^2)
  linarith only [he,r.combined,mul_le_mul_of_nonneg_left
    (price_piece r (h i) (hk i)) (sq_nonneg (m:ℝ))]

end Ramsey.CoreMix
