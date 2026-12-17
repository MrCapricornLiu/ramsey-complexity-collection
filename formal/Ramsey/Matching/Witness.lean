module
public import Ramsey.Matching.Threshold
public import Ramsey.Matching.Light

/-! # A failure forces many bad columns at one fixed description -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {s n κ : ℕ} [NeZero n]

/-- The failure test for one independently signed column. -/
def unlucky (S : Side s n → Prop) (κ : ℕ) (j : Fin s) (b : Fin n → Bool) : Prop :=
  Fails (weight S j) (trans S (tiny κ 2048) j) (tiny κ 162) b

def frequent (S : Side s n → Prop) (κ : ℕ) (j : Fin s) (R : Panel n) : Prop :=
  tiny κ 162 ≤ 𝔼 z, mark (unlucky S κ j (column R z))

abbrev Address (s n κ : ℕ) := Code s n κ × Finset (Fin s) × Fin s

def Trigger (d : Address s n κ) (R : MatchBits s n) : Prop :=
  let S := region d.1 d.2.1
  0 < dens S ∧ frequent S κ d.2.2 (R d.2.2)

theorem scaled_signal (a : Scale s n κ) {S : Side s n → Prop} (hS : 0 < dens S)
    {j : Fin s} (hj : dens S ≤ 8 * dens (Light S (tiny κ 2048) j)) (R : Panel n)
    (h : Fin n → ℝ) (f : Table s n)
    (hb : ∀ x, S x → tiny κ 160 ≤ 4 * bias j R h f x) :
    tiny κ 160 ≤ 32 * 𝔼 z, atColumn S (tiny κ 2048) j R h f z := by
  let T := Light S (tiny κ 2048) j
  have he (x : Side s n) :
      tiny κ 160 * mark (T x) ≤ 4 * (mark (T x) * bias j R h f x) := by
    by_cases hx : T x
    · rw [mark_of hx, mul_one, one_mul]
      exact hb x hx.1
    · rw [mark_not hx, mul_zero, zero_mul, mul_zero]
  have hp := expect_le_expect (s := univ) fun x _ => he x
  rw [← mul_expect, ← mul_expect, ← avg_column hS] at hp
  change tiny κ 160 * dens T ≤ _ at hp
  apply le_of_mul_le_mul_right _ hS
  change dens S ≤ 8 * dens T at hj
  linarith only [hp, mul_le_mul_of_nonneg_left hj (a.tiny_pos 160).le]

theorem signal_upper (a : Scale s n κ) {S : Side s n → Prop} (hS : 0 < dens S)
    {j : Fin s} (R : Panel n) {h : Fin n → ℝ} {f : Table s n}
    (hh : ∀ z, |h z| ≤ 1) (hf : Admissible j f) (z : Fin n) :
    atColumn S (tiny κ 2048) j R h f z ≤
      tiny κ 162 + mark (unlucky S κ j (column R z)) := by
  have ht := test_bound hh hf z
  apply (le_abs_self _).trans
  by_cases hz : unlucky S κ j (column R z)
  · rw [mark_of hz]
    exact ((light_kernel hS (a.tiny_pos 2048).le j).bounded (column R z) ht).trans
      (le_add_of_nonneg_left (a.tiny_pos _).le)
  · rw [mark_not hz, add_zero]
    exact not_lt.mp fun hc => hz ⟨_,ht,hc⟩

theorem many_columns (a : Scale s n κ) {S : Side s n → Prop} (hS : 0 < dens S)
    {j : Fin s} (hj : dens S ≤ 8 * dens (Light S (tiny κ 2048) j)) (R : Panel n)
    {h : Fin n → ℝ} {f : Table s n} (hh : ∀ z, |h z| ≤ 1) (hf : Admissible j f)
    (hb : ∀ x, S x → tiny κ 160 ≤ 4 * bias j R h f x) :
    frequent S κ j R := by
  have hu := expect_le_expect (s := univ) fun z _ => signal_upper a hS R hh hf z
  rw [expect_add_distrib, Fintype.expect_const] at hu
  have ht : 64 * tiny κ 162 ≤ tiny κ 160 :=
    a.spend (a := 1) (by rw [pow_one]; exact a.k64) (by decide)
  unfold frequent
  linarith only [ht, hu, scaled_signal a hS hj R h f hb]

/-- The final witness has no real-valued parameters. -/
theorem triggered (a : Scale s n (unitScale n)) {R : MatchBits s n} (hbad : ¬ Matched R) :
    ∃ d : Address s n (unitScale n), Trigger d R := by
  obtain ⟨h,f,hh,hf,hb⟩ := large_response hbad
  obtain ⟨C,J,hJ,hS,hrest⟩ := region_capture a R h f hh hf hb
  obtain ⟨j,hj,hj'⟩ := light_exists a hS hJ
  obtain ⟨h',hh',hb'⟩ := hrest j hj
  have hp := (a.tiny_pos _).trans_le hS
  exact ⟨(C,J,j), hp, many_columns a hp hj' (R j) hh' (hf j) hb'⟩

omit [NeZero n] in
theorem double_pow (a : Scale s n κ) {m l : ℕ} (hm : m < l) : 2 * κ^m ≤ κ^l := by
  have hle := Nat.pow_le_pow_right a.kpos (show m + 1 ≤ l from hm)
  rw [pow_succ'] at hle
  exact (Nat.mul_le_mul_right _ (show 2 ≤ κ by have := a.large; omega)).trans hle

omit [NeZero n] in
theorem scale_times_n (a : Scale s n κ) {m : ℕ} (hm : 1 ≤ m) : κ ≤ κ^m * n := by
  have he := Nat.pow_le_pow_right a.kpos hm
  rw [pow_one] at he
  exact he.trans (Nat.le_mul_of_pos_right _ a.npos)

omit [NeZero n] in
theorem address_card (a : Scale s n κ) :
    Fintype.card (Address s n κ) ≤ κ^(κ^500 * n) := by
  have h₀ := a.kpos
  have hr : 2 * (κ^404 * n) ≤ κ^500 * n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (double_pow a (by decide))
  have h₂ : 2 ≤ κ^404 * n :=
    (show 2 ≤ κ by have := a.large; omega).trans (scale_times_n a (by decide))
  simp only [Address, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  refine (Nat.mul_le_mul (card_code a) (Nat.mul_le_mul a.rk a.r_le)).trans ?_
  rw [← sq, ← pow_add]
  exact Nat.pow_le_pow_right h₀ (by omega)


end Ramsey.Matching
