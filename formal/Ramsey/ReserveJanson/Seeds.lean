module
public import Ramsey.ReserveJanson.SpreadGoal

/-! # Counting seeds with fixed entries and mixing their distributions -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {I X V J : Type} {L : ℕ}

theorem mix_projection [Fintype X] (v : X → I → V) (G : Finset (Seed J L))
    (w : Seed J L → X → ℝ) (U : Finset I) (x : X) :
    projection v (mix G w) U x = 𝔼 z ∈ G, projection v (w z) U x := by
  simp only [projection, mix, expect_sum_comm, expect_mul]

variable [Fintype J] [DecidableEq J]

theorem good_nonempty {G : Finset (Seed J L)} (hL : 0 < L)
    (hm : Fintype.card (Seed J L) ≤ 2 * G.card) : G.Nonempty := by
  have hp : 0 < Fintype.card (Seed J L) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    positivity
  exact card_pos.mp (by omega)

/-- Replace the common entries with an arbitrary fresh string. The other
entries still distinguish all seeds in the fibre, giving an injection. -/
theorem fibre_count (Z : Finset (Seed J L)) (S : Finset J)
    (same : ∀ z ∈ Z, ∀ u ∈ Z, ∀ j ∈ S, z j = u j) :
    L ^ S.card * Z.card ≤ Fintype.card (Seed J L) := by
  let write (p : (↥S → Fin L) × ↥Z) (j : J) :=
    if hj : j ∈ S then p.1 ⟨j,hj⟩ else p.2.1 j
  have hi : Function.Injective write := by
    intro p q h
    apply Prod.ext
    · funext j
      simpa [write, j.2] using congrFun h j.1
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ S
    · exact same _ p.2.2 _ q.2.2 j hj
    simpa [write, hj] using congrFun h j
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    using Fintype.card_le_of_injective write hi

private theorem mean_on_fibre {G : Finset (Seed J L)} (hL : 0 < L)
    (hm : Fintype.card (Seed J L) ≤ 2 * G.card) (S : Finset J)
    (f : Seed J L → ℝ) (H : ℝ) (hH : 0 ≤ H) (hf : ∀ z ∈ G, f z ≤ H)
    (pin : ∀ z ∈ G, 0 < f z → ∀ u ∈ G, 0 < f u → ∀ j ∈ S, z j = u j) :
    (L : ℝ) ^ S.card * (𝔼 z ∈ G, f z) ≤ 2 * H := by
  let Z := G.filter fun z => 0 < f z
  have hc : (L : ℝ) ^ S.card * Z.card ≤ 2 * G.card := by
    have hZ : L ^ S.card * Z.card ≤ 2 * G.card := by
      refine le_trans (fibre_count Z S ?_) hm
      intro z hz u hu
      exact pin z (mem_filter.mp hz).1 (mem_filter.mp hz).2
        u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    exact_mod_cast hZ
  have hs : (∑ z ∈ G, f z) ≤ Z.card * H := by
    calc
      _ ≤ ∑ z ∈ G, if 0 < f z then H else 0 := by
        refine sum_le_sum fun z hz => ?_
        split
        · exact hf z hz
        exact le_of_not_gt ‹¬ 0 < f z›
      _ = ∑ _z ∈ Z, H := (sum_filter _ _).symm
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hg : (0 : ℝ) < G.card := Nat.cast_pos.mpr (card_pos.mpr (good_nonempty hL hm))
  rw [expect_eq_sum_div_card, ← mul_div_assoc, div_le_iff₀ hg]
  calc
    _ ≤ (L : ℝ) ^ S.card * (Z.card * H) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 2 * H * G.card := by
      rw [← mul_assoc, mul_right_comm (2 : ℝ) H]
      exact mul_le_mul_of_nonneg_right hc hH

variable [Fintype X] {F : Finset (I × I)} {v : X → I → V} {K : I → Finset J}
    {code : I → V → Seed J L} {G : Finset (Seed J L)} {w : Seed J L → X → ℝ}

theorem Seeded.mixed (h : Seeded F v K code G w) : Distribution (mix G w) := by
  refine ⟨fun x => expect_nonneg fun z hz => (h.prob z hz).1 x, ?_⟩
  unfold mix
  rw [← expect_sum_comm]
  calc
    _ = 𝔼 _z ∈ G, (1 : ℝ) := expect_congr rfl fun z hz => (h.prob z hz).2
    _ = _ := expect_const (good_nonempty h.alphabet h.many) _

theorem Seeded.fixed (h : Seeded F v K code G w) {z : Seed J L} (hz : z ∈ G)
    {U : Finset I} {x : X} (hp : 0 < projection v (w z) U x) :
    ∀ i ∈ U, ∀ j ∈ K i, z j = code i (v x i) j := by
  obtain ⟨y,hy⟩ : ∃ y, 0 < w z y * flag (∀ i ∈ U, v x i = v y i) := by
    by_contra! hzero
    exact (not_le_of_gt hp) (sum_nonpos fun y _ => hzero y)
  by_cases hx : ∀ i ∈ U, v x i = v y i
  · rw [flag, ite_eq_left hx, mul_one] at hy
    intro i hi j hj
    rw [hx i hi]
    exact h.pins z hz y hy i j hj
  simp only [flag, ite_eq_right hx, mul_zero, lt_self_iff_false] at hy

theorem pair : PairGoal := by
  intro I X V J _ _ _ _ L F v K code G w h
  refine ⟨h.mixed, ?_⟩
  intro p hp x H hH hm
  rw [← card_union_of_disjoint (h.disjoint p hp), mix_projection]
  refine mean_on_fibre h.alphabet h.many _ _ H hH hm ?_
  intro z hz hzx u hu hux j hj
  have he (i : I) (hi : i ∈ ({p.1,p.2} : Finset I)) (hk : j ∈ K i) : z j = u j :=
    (h.fixed hz hzx i hi j hk).trans (h.fixed hu hux i hi j hk).symm
  rcases mem_union.mp hj with h₁ | h₂
  · exact he _ (mem_insert_self _ _) h₁
  exact he _ (by simp) h₂

end Ramsey.ReserveJanson
