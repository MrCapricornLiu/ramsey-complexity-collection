module
public import Ramsey.Matching.Views

/-! # Ordered resampling selects a light column of a dense set -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {s n κ : ℕ} [NeZero n]

/-- Conditioning on all other coordinates does not change the list to test. -/
theorem hit_update (S : Side s n → Prop) (θ : ℝ) (c : Bool) (j : Fin s)
    (x : Side s n) (u : Fin n) :
    Hit S θ c j (update x j u) ↔ Heavy S θ j (node c j x) u := by
  have h : ¬ before c j j := by cases c <;> simp [before]
  rw [Hit, node, view_update h, update_self]
  rfl

theorem hit_previous (S : Side s n → Prop) (θ : ℝ) {c : Bool} {i j : Fin s}
    (h : before c i j) (x : Side s n) (u : Fin n) :
    Hit S θ c i (update x j u) ↔ Hit S θ c i x := by
  have he : i ≠ j := by
    intro he
    subst j
    cases c <;> simp [before] at h
  rw [Hit, node, view_update (before_asymm h), update_of_ne he]
  rfl

theorem last_before (c : Bool) (T : Finset (Fin s)) (hT : T.Nonempty) :
    ∃ j ∈ T, ∀ i ∈ T.erase j, before c i j := by
  cases c
  · refine ⟨T.max' hT, T.max'_mem _, ?_⟩
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    exact lt_of_le_of_ne (T.le_max' i hi) hne
  · refine ⟨T.min' hT, T.min'_mem _, ?_⟩
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    exact lt_of_le_of_ne (T.min'_le i hi) hne.symm

theorem hit_one (a : Scale s n κ) (S : Side s n → Prop) (c : Bool) (j : Fin s)
    (x : Side s n) :
    (𝔼 u, mark (Hit S (tiny κ 2048) c j (update x j u))) ≤ tiny κ 2048 := by
  simp_rw [hit_update]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ a.n0]
  apply le_of_mul_le_mul_right _ (a.tiny_pos 2048)
  refine (heavy_count S j (node c j x) _).trans ?_
  rw [mul_right_comm, tiny_mul, show 2048 + 2048 = 4096 by rfl, tiny,
    one_div, inv_mul_eq_div]
  exact (one_le_div (pow_pos a.k0 _)).mpr a.nlo

def AllHits (S : Side s n → Prop) (θ : ℝ) (c : Bool) (T : Finset (Fin s))
    (x : Side s n) : Prop := ∀ i ∈ T, Hit S θ c i x

theorem allHits_update (S : Side s n → Prop) (θ : ℝ) (c : Bool) (T : Finset (Fin s))
    {j : Fin s} (hj : j ∈ T) (hl : ∀ i ∈ T.erase j, before c i j)
    (x : Side s n) (u : Fin n) :
    AllHits S θ c T (update x j u) ↔
      AllHits S θ c (T.erase j) x ∧ Hit S θ c j (update x j u) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, h j hj⟩
    exact (hit_previous S θ (hl i hi) x u).mp (h i (mem_erase.mp hi).2)
  · rintro ⟨h,hj'⟩ i hi
    by_cases he : i = j
    · exact he ▸ hj'
    · have hm := mem_erase.mpr ⟨he,hi⟩
      exact (hit_previous S θ (hl i hm) x u).mpr (h i hm)

/-- Expose a prescribed set of hit coordinates in the order specified by `c`. -/
theorem allHits_small (a : Scale s n κ) (S : Side s n → Prop) (c : Bool)
    (T : Finset (Fin s)) :
    dens (AllHits S (tiny κ 2048) c T) ≤ tiny κ 2048 ^ T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he | he
    · subst T
      simp [dens, AllHits]
    obtain ⟨j,hj,hl⟩ := last_before c T he
    have hprev := ih (T.erase j) (erase_ssubset hj)
    rw [← card_erase_add_one hj, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hprev (a.tiny_pos _).le)
    unfold dens
    rw [avg_update j, expect_mul]
    refine expect_le_expect fun x _ => ?_
    simp_rw [allHits_update S _ c T hj hl, mark_and, ← mul_expect]
    exact mul_le_mul_of_nonneg_left (hit_one a S c j x) (mark_nonneg _)

def hits (S : Side s n → Prop) (θ : ℝ) (c : Bool) (x : Side s n) : Finset (Fin s) :=
  univ.filter fun j => Hit S θ c j x

def Many (S : Side s n → Prop) (θ : ℝ) (c : Bool) (x : Side s n) : Prop :=
  s ≤ 8 * (hits S θ c x).card

theorem many_small (a : Scale s n κ) (S : Side s n → Prop) (c : Bool) :
    dens (Many S (tiny κ 2048) c) ≤ tiny κ (250*s) := by
  let P (T : Finset (Fin s)) (x : Side s n) :=
    s ≤ 8 * T.card ∧ AllHits S (tiny κ 2048) c T x
  have hP (T : Finset (Fin s)) : dens (P T) ≤ tiny κ (256*s) := by
    by_cases hT : s ≤ 8 * T.card
    · have h := allHits_small a S c T
      rw [tiny_pow] at h
      exact (dens_mono (fun _ h => h.2)).trans (h.trans (a.tiny_mono (by omega)))
    · simp only [P, hT, false_and, dens, mark_not not_false,
        Fintype.expect_const]
      exact (a.tiny_pos _).le
  have hm (x : Side s n) (hx : Many S (tiny κ 2048) c x) : ∃ T, P T x :=
    ⟨hits S (tiny κ 2048) c x, hx, fun _ hi => (mem_filter.mp hi).2⟩
  refine (mark_union _ P hm hP).trans ?_
  rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have := a.rows
  exact a.spend (a := 1) (by rw [pow_one]; exact a.twor) (by omega)

theorem many_relative (a : Scale s n κ) {S : Side s n → Prop}
    (hS : tiny κ (72*s) ≤ dens S) (c : Bool) :
    4 * dens (Many S (tiny κ 2048) c) ≤ dens S := by
  refine (mul_le_mul_of_nonneg_left (many_small a S c) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have := a.rows
  exact (a.spend (a := 1) (by rw [pow_one]; linarith [a.k64]) (by omega)).trans hS

theorem mark_three {P Q R W : Prop} (h : P → Q ∨ R ∨ W) :
    mark P ≤ mark Q + mark R + mark W := by
  by_cases hp : P
  · rw [mark_of hp]
    rcases h hp with hq | hr | hw
    · rw [mark_of hq]; linarith [mark_nonneg R, mark_nonneg W]
    · rw [mark_of hr]; linarith [mark_nonneg Q, mark_nonneg W]
    · rw [mark_of hw]; linarith [mark_nonneg Q, mark_nonneg R]
  · rw [mark_not hp]
    exact add_nonneg (add_nonneg (mark_nonneg _) (mark_nonneg _)) (mark_nonneg _)

def Few (S : Side s n → Prop) (θ : ℝ) (x : Side s n) : Prop :=
  S x ∧ ∀ c, ¬ Many S θ c x

theorem few_large (a : Scale s n κ) {S : Side s n → Prop}
    (hS : tiny κ (72*s) ≤ dens S) :
    dens S ≤ 2 * dens (Few S (tiny κ 2048)) := by
  have he (θ : ℝ) : dens S ≤ dens (Few S θ) +
      dens (Many S θ false) + dens (Many S θ true) := by
    unfold dens
    rw [← expect_add_distrib, ← expect_add_distrib]
    refine expect_le_expect fun x _ => mark_three fun hx => ?_
    by_cases hf : Many S θ false x
    · exact .inr (.inl hf)
    by_cases ht : Many S θ true x
    · exact .inr (.inr ht)
    exact .inl ⟨hx, fun c => by cases c <;> assumption⟩
  linarith only [he (tiny κ 2048), many_relative a hS false, many_relative a hS true]

theorem light_count (S : Side s n → Prop) (θ : ℝ) (J : Finset (Fin s))
    (hJ : s ≤ 2 * J.card) (x : Side s n) :
    (s : ℝ) * mark (Few S θ x) ≤ 4 * ∑ j ∈ J, mark (Light S θ j x) := by
  by_cases hx : Few S θ x
  · rw [mark_of hx, mul_one]
    have he (j : Fin s) : (1:ℝ) ≤ mark (Light S θ j x) +
        mark (Hit S θ false j x) + mark (Hit S θ true j x) := by
      rw [← mark_of hx.1]
      apply mark_three
      intro hs
      by_cases hf : Hit S θ false j x
      · exact .inr (.inl hf)
      by_cases ht : Hit S θ true j x
      · exact .inr (.inr ht)
      exact .inl ⟨hs, fun c => by cases c <;> assumption⟩
    have hc (c : Bool) : 8 * ∑ j ∈ J, mark (Hit S θ c j x) ≤ (s:ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => mark_nonneg _))
        (by norm_num : (0:ℝ) ≤ 8)) ?_
      rw [mark_sum, Fintype.card_subtype]
      exact_mod_cast (not_le.mp (hx.2 c)).le
    have hp := sum_le_sum (s := J) fun j _ => he j
    rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib] at hp
    have hj : (s:ℝ) ≤ 2 * J.card := by exact_mod_cast hJ
    linarith only [hp, hc true, hc false, hj]
  · rw [mark_not hx, mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mark_nonneg _)

/-- In any prescribed half of the positions, some position keeps at least an
eighth of the original density after both heavy lists are removed. -/
theorem light_exists (a : Scale s n κ) {S : Side s n → Prop}
    (hS : tiny κ (72*s) ≤ dens S) {J : Finset (Fin s)} (hJ : s ≤ 2 * J.card) :
    ∃ j ∈ J, dens S ≤ 8 * dens (Light S (tiny κ 2048) j) := by
  have hp := expect_le_expect (s := univ) fun x _ => light_count S (tiny κ 2048) J hJ x
  rw [← mul_expect, ← mul_expect, expect_sum_comm] at hp
  change (s:ℝ) * dens (Few S (tiny κ 2048)) ≤
    4 * ∑ j ∈ J, dens (Light S (tiny κ 2048) j) at hp
  by_contra! hn
  have hj : J.Nonempty := card_pos.mp (by have := a.rows; omega)
  have ht := sum_lt_sum_of_nonempty hj hn
  rw [← mul_sum, sum_const, nsmul_eq_mul] at ht
  have hc : (J.card : ℝ) ≤ s := by exact_mod_cast (J.card_le_univ.trans (Fintype.card_fin s).le)
  linarith only [hp, ht, mul_le_mul_of_nonneg_right hc (dens_nonneg S),
    mul_le_mul_of_nonneg_left (few_large a hS) (Nat.cast_nonneg s)]

end Ramsey.Matching
