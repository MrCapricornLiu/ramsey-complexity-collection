module
public import Ramsey.Matching.Sampling

/-! # Finite descriptions of product averages -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {s n κ : ℕ}

theorem prod_bounded {I : Type} {f : I → ℝ} (hf : ∀ i, |f i| ≤ 1) (T : Finset I) :
    |∏ i ∈ T, f i| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf _)

theorem prod_error {I : Type} {f g : I → ℝ} {ε : ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (he : ∀ i, |f i - g i| ≤ ε)
    (T : Finset I) :
    |(∏ i ∈ T, f i) - ∏ i ∈ T, g i| ≤ T.card * ε := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    refine (abs_sub_le _ (f i * ∏ j ∈ T, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) (prod_bounded hg T)).trans (he i))

def digit {d : ℕ} (a : Fin (d+1)) : ℝ := 2 * a.val / (d:ℝ) - 1

theorem digit_bound {d : ℕ} (hd : 0 < d) (a : Fin (d+1)) : |digit a| ≤ 1 := by
  have ha : (a.val : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  unfold digit
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  exact ⟨by rw [neg_add_cancel]; positivity, by linarith⟩

theorem choose_digit {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ a : Fin (d+1), |digit a - x| ≤ 2 / (d:ℝ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  let y := (x+1) * d / 2
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hy : 0 ≤ y := by unfold y; nlinarith
  have hz : y ≤ d := by unfold y; nlinarith
  let a : Fin (d+1) := ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hz)⟩
  refine ⟨a, ?_⟩
  have h₁ : (a.val : ℝ) ≤ y := Nat.floor_le hy
  have h₂ : y < (a.val : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold y at h₁ h₂
  rw [digit, abs_sub_le_iff]
  constructor <;> field_simp <;> linarith

abbrev Block (s n κ : ℕ) :=
  Fin (κ^400) → Fin s → Fin n → Fin (κ^170+1)

abbrev Code (s n κ : ℕ) := Fin s → Block s n κ

def score (C : Block s n κ) (x : Side s n) : ℝ :=
  𝔼 l, ∏ i, digit (C l i (x i))

theorem digit_error (a : Scale s n κ) :
    (s:ℝ) * (2 / ↑(κ^170 : ℕ)) ≤ tiny κ 162 := by
  rw [Nat.cast_pow, show (2:ℝ) / (κ:ℝ)^170 = 2 * tiny κ 170 by
    rw [tiny, ← mul_div_assoc, mul_one], ← mul_assoc]
  apply a.spend (a := 2) _ (by decide)
  rw [sq]
  exact mul_le_mul a.rr a.k2 (by norm_num) a.k0.le

theorem approx_error (a : Scale s n κ) :
    4 * (tiny κ 162 + tiny κ 162) ≤ tiny κ 160 := by
  rw [← two_mul, ← mul_assoc]
  exact a.spend (a := 1) (by rw [pow_one]; linarith [a.k64]) (by decide)

/-- Up to a uniform error on *every* point, the only information retained about
the tables and signs is a bounded number of rounded one-variable functions. -/
theorem encode [NeZero n] (a : Scale s n κ)
    (F : Fin n → Fin s → Fin n → ℝ) (hF : ∀ z i u, |F z i u| ≤ 1) :
    ∃ C : Block s n κ, ∀ x : Side s n,
      4 * |score C x - 𝔼 z, ∏ i, F z i (x i)| ≤ tiny κ 160 := by
  have : NeZero (κ^400) := ⟨(pow_pos a.kpos _).ne'⟩
  let G (x : Side s n) (z : Fin n) := ∏ i, F z i (x i)
  have hG (x : Side s n) (z : Fin n) : |G x z| ≤ 1 :=
    prod_bounded (fun i => hF z i (x i)) univ
  obtain ⟨t,ht⟩ := samples_exist a G hG
  have hd : 0 < κ^170 := pow_pos a.kpos _
  choose C hC using fun l i u => choose_digit hd (hF (t l) i u)
  refine ⟨C, fun x => ?_⟩
  have he : |score C x - 𝔼 l, G x (t l)| ≤ tiny κ 162 := by
    unfold score
    rw [← expect_sub_distrib]
    apply avg_bounded
    intro l
    refine (prod_error (fun i => digit_bound hd (C l i (x i)))
      (fun i => hF (t l) i (x i)) (fun i => hC l i (x i)) univ).trans ?_
    rw [card_univ, Fintype.card_fin]
    exact digit_error a
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (approx_error a)
  exact (abs_sub_le _ _ _).trans (add_le_add he (ht x))

theorem card_code (a : Scale s n κ) :
    Fintype.card (Code s n κ) ≤ κ^(κ^404 * n) := by
  have hd : κ^170+1 ≤ κ^171 := by
    have h := Nat.mul_le_mul_left (κ^170) (show 2 ≤ κ by have := a.large; omega)
    have hp := pow_pos a.kpos 170
    rw [show 171 = 170+1 by rfl, pow_succ κ 170]
    omega
  have ht : 171 ≤ κ^2 := (by decide : 171 ≤ 64^2).trans (Nat.pow_le_pow_left a.large 2)
  simp only [Code, Block, Fintype.card_fun, Fintype.card_fin]
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left hd _) _) _) _).trans ?_
  simp only [← pow_mul]
  apply Nat.pow_le_pow_right a.kpos
  calc
    171 * n * s * κ^400 * s ≤ κ^2 * n * κ * κ^400 * κ := by
      have := a.r_le
      gcongr
    _ = κ^404 * n := by ring

end Ramsey.Matching
