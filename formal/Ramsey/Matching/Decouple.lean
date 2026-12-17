module
public import Ramsey.Matching.Bias

/-! # Decoupling the arbitrary full-side weight -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem bounded_cauchy {h : Y → ℝ} (hh : ∀ y, |h y| ≤ 1) (f : Y → ℝ) :
    |𝔼 y, h y * f y|^2 ≤ 𝔼 y, (f y)^2 := by
  rw [sq_abs]
  let c := 𝔼 y, h y * f y
  have he (y : Y) : 2*c*(h y*f y) ≤ c^2 + (f y)^2 := by
    have hw : (h y)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hh y) 2
    nlinarith only [sq_nonneg (c * h y - f y), mul_le_mul_of_nonneg_left hw (sq_nonneg c)]
  have hc := expect_le_expect (s := univ) fun y _ => he y
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at hc
  change 2*c*c ≤ _ at hc
  change c^2 ≤ _
  linarith

theorem decouple {h : Y → ℝ} (hh : ∀ y, |h y| ≤ 1)
    (F : X → Y → ℝ) {c : ℝ} (hc : c < |𝔼 x, 𝔼 y, h y * F x y|^2) :
    ∃ w, c < 𝔼 x, 𝔼 y, F w y * F x y := by
  rw [expect_comm] at hc
  simp_rw [← mul_expect] at hc
  have he := hc.trans_le (bounded_cauchy hh (fun y => 𝔼 x, F x y))
  have hs (y : Y) : (𝔼 x, F x y)^2 = 𝔼 w, 𝔼 x, F w y * F x y := by
    simp_rw [← mul_expect, ← expect_mul, sq]
  simp_rw [hs] at he
  rw [expect_comm] at he
  obtain ⟨w,_,hw⟩ := exists_lt_of_lt_expect univ_nonempty he
  rw [expect_comm] at hw
  exact ⟨w, hw⟩

variable {s n : ℕ}

def weighted (R : MatchBits s n) (g : Side s n → ℝ) (f : Fin s → Table s n)
    (x y : Side s n) : ℝ :=
  g x * ∏ j, cross j (R j) (f j) x (y j)

theorem row_pair (R : MatchBits s n) {g : Side s n → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (f : Fin s → Table s n) (w x : Side s n) :
    (𝔼 y, weighted R g f w y * weighted R g f x y) ≤
      ∏ j, |bias j (R j) (cross j (R j) (f j) w) (f j) x| := by
  let H (j : Fin s) (z : Fin n) :=
    cross j (R j) (f j) w z * cross j (R j) (f j) x z
  have he (y : Side s n) : weighted R g f w y * weighted R g f x y =
      (g w * g x) * ∏ j, H j (y j) := by
    unfold weighted H
    rw [prod_mul_distrib]
    ring
  simp_rw [he, ← mul_expect, avg_product H]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_prod]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (mul_bounded (hg w) (hg x))

theorem step_eq (n : ℕ) : stepSize n = tiny (unitScale n) 32 := by
  unfold stepSize tiny unitScale
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm]

/-- A failed matching inequality supplies one bounded scalar function per
column. These functions may depend on all signs, via the chosen row `w`. -/
theorem large_response [NeZero n] {R : MatchBits s n} (hbad : ¬ Matched R) :
    ∃ (h : Fin s → Fin n → ℝ) (f : Fin s → Table s n),
      (∀ j z, |h j z| ≤ 1) ∧ (∀ j, Admissible j (f j)) ∧
      tiny (unitScale n) (64*s) < 𝔼 x, ∏ j, |bias j (R j) (h j) (f j) x| := by
  unfold Matched at hbad
  push Not at hbad
  obtain ⟨g,h,F,hg,hh,hF,hgt⟩ := hbad
  let f (j : Fin s) : Table s n := fun i => F i j
  have hf (j : Fin s) : Admissible j (f j) := fun i hne => hF i j hne
  have he : stepSize n ^ s < |𝔼 x, 𝔼 y, h y * weighted R g f x y| := by
    simp only [weighted, cross, f, ← mul_assoc, mul_comm (h _) (g _)]
    exact hgt
  have hsq := pow_lt_pow_left₀ he (by unfold stepSize; positivity) (by decide : 2 ≠ 0)
  rw [step_eq, tiny_pow, tiny_pow, show 32*s*2 = 64*s by omega] at hsq
  obtain ⟨w,hw⟩ := decouple hh (weighted R g f) hsq
  exact ⟨fun j => cross j (R j) (f j) w, f,
    fun j => cross_bound _ (hf j) w, hf,
    hw.trans_le (expect_le_expect fun x _ => row_pair R hg f w x)⟩

end Ramsey.Matching
