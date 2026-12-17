module
public import Ramsey.Matching.Decouple

/-! # A large product yields a dense region given by finite data -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {s n κ : ℕ}

abbrev Orientation (s : ℕ) := Finset (Fin s) × (Fin s → Bool)

def Strong (b : Fin s → Side s n → ℝ) (κ : ℕ) (p : Orientation s) (x : Side s n) : Prop :=
  s ≤ 2 * p.1.card ∧ ∀ j ∈ p.1, tiny κ 160 ≤ spin (p.2 j) * b j x

theorem orient (x : ℝ) : spin (decide (0 ≤ x)) * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [spin, hx, abs_of_nonneg hx]
  · simp [spin, hx, abs_of_neg (lt_of_not_ge hx)]

theorem small_product (a : Scale s n κ) (b : Fin s → Side s n → ℝ)
    (hb : ∀ j x, |b j x| ≤ 1) (x : Side s n) (hx : ¬ ∃ p, Strong b κ p x) :
    (∏ j, |b j x|) ≤ tiny κ (80*s) := by
  let J := univ.filter fun j => tiny κ 160 ≤ |b j x|
  have hj : ¬ s ≤ 2 * J.card := by
    intro hs
    refine hx ⟨(J, fun j => decide (0 ≤ b j x)), hs, ?_⟩
    intro j h
    change tiny κ 160 ≤ spin (decide (0 ≤ b j x)) * b j x
    rw [orient]
    exact (mem_filter.mp h).2
  let W := univ \ J
  have he : W.card + J.card = s := by
    simpa only [card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ J)
  have hw (j : Fin s) (h : j ∈ W) : |b j x| ≤ tiny κ 160 := by
    exact (not_le.mp (fun e => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _, e⟩))).le
  refine (prod_le_prod_of_subset_of_le_one₀ (subset_univ W) (fun _ _ => abs_nonneg _)
    (fun j _ _ => hb j x)).trans ((prod_le_prod₀ (fun _ _ => abs_nonneg _) hw).trans ?_)
  rw [prod_const, tiny_pow]
  exact a.tiny_mono (by omega)

theorem orientation_card (a : Scale s n κ) :
    (Fintype.card (Orientation s) : ℝ) ≤ (κ:ℝ)^2 := by
  simp only [Orientation, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq]
  exact mul_le_mul a.twor a.twor (by positivity) a.k0.le

theorem orientation_cost (a : Scale s n κ) :
    tiny κ (80*s) + (Fintype.card (Orientation s) : ℝ) * tiny κ (72*s) ≤
      tiny κ (64*s) := by
  have := a.rows
  have h₁ : tiny κ (80*s) ≤ tiny κ (68*s) := a.tiny_mono (by omega)
  have h₂ := a.spend (b := 68*s) (c := 72*s) (orientation_card a) (by omega)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  exact a.spend (a := 1) (by rw [pow_one]; exact a.k2) (by omega)

theorem dense_orientation [NeZero n] (a : Scale s n κ) (b : Fin s → Side s n → ℝ)
    (hb : ∀ j x, |b j x| ≤ 1) (h : tiny κ (64*s) < 𝔼 x, ∏ j, |b j x|) :
    ∃ p, tiny κ (72*s) ≤ dens (Strong b κ p) := by
  let A (x : Side s n) := ∃ p, Strong b κ p x
  have he (x : Side s n) : (∏ j, |b j x|) ≤ tiny κ (80*s) + mark (A x) := by
    by_cases hx : A x
    · rw [mark_of hx]
      exact (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hb j x)).trans
        (le_add_of_nonneg_left (a.tiny_pos _).le)
    · rw [mark_not hx, add_zero]
      exact small_product a b hb x hx
  have hp := h.trans_le (expect_le_expect fun x _ => he x)
  rw [expect_add_distrib, Fintype.expect_const] at hp
  by_contra! hn
  have hu := mark_union A (Strong b κ) (fun _ hx => hx) (fun p => (hn p).le)
  exact hp.not_ge ((add_le_add_right hu _).trans (orientation_cost a))

/-- The region can be reconstructed without access to the original random bits. -/
def region (C : Code s n κ) (J : Finset (Fin s)) (x : Side s n) : Prop :=
  ∀ j ∈ J, tiny κ 160 ≤ 2 * score (C j) x

theorem region_capture [NeZero n] (a : Scale s n κ) (R : MatchBits s n)
    (h : Fin s → Fin n → ℝ) (f : Fin s → Table s n)
    (hh : ∀ j z, |h j z| ≤ 1) (hf : ∀ j, Admissible j (f j))
    (hb : tiny κ (64*s) < 𝔼 x, ∏ j, |bias j (R j) (h j) (f j) x|) :
    ∃ (C : Code s n κ) (J : Finset (Fin s)),
      s ≤ 2 * J.card ∧ tiny κ (72*s) ≤ dens (region C J) ∧
      ∀ j ∈ J, ∃ h' : Fin n → ℝ, (∀ z, |h' z| ≤ 1) ∧
        ∀ x, region C J x → tiny κ 160 ≤ 4 * bias j (R j) h' (f j) x := by
  let b (j : Fin s) := bias j (R j) (h j) (f j)
  obtain ⟨p,hp⟩ := dense_orientation a b (fun j => bias_bound _ (hh j) (hf j)) hb
  have hj : s ≤ 2 * p.1.card := by
    by_contra hn
    have he : dens (Strong b κ p) = 0 := by simp [dens, Strong, hn]
    exact (a.tiny_pos _).not_ge (hp.trans he.le)
  let h' (j : Fin s) (z : Fin n) := spin (p.2 j) * h j z
  have hh' (j : Fin s) (z : Fin n) : |h' j z| ≤ 1 :=
    mul_bounded (abs_spin _).le (hh j z)
  choose C hC using fun j => encode_bias a (R j) (hh' j) (hf j)
  refine ⟨C, p.1, hj, hp.trans (dens_mono ?_), ?_⟩
  · intro x hx j hj'
    have he : tiny κ 160 ≤ bias j (R j) (h' j) (f j) x := by
      unfold h'
      rw [bias_scale]
      exact hx.2 j hj'
    linarith only [he, hC j x, neg_le_abs (score (C j) x - bias j (R j) (h' j) (f j) x),
      a.tiny_pos 160]
  · intro j hj'
    refine ⟨h' j, hh' j, fun x hx => ?_⟩
    linarith only [hx j hj', hC j x, le_abs_self (score (C j) x - bias j (R j) (h' j) (f j) x)]

end Ramsey.Matching
