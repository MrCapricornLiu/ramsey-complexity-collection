module
public import Ramsey.LayerRank.Estimates

/-! # Conditional estimates from a prescribed lower bound on each cut rank -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} [LinearOrder I] [Fintype I] {t q : ℕ} {S J e : Finset I}

theorem pinned_fee (ht : 4 ≤ t) (hS : S.card = t) (hJ : J ⊆ S)
    (x : World I (t-1)) (hq : ∀ i ∈ S \ J, q ≤ sep false x J i) :
    (𝔼 y, fee false (S \ J) J J q (bits t+1) (pin J x y)) ≤ 4 := by
  have hh : 0 < t-1 := by omega
  have := cells_nonempty (t-1) 0 hh
  have he := expose hh false (S \ J) J J (pin J x) (fun _ => 1) (fun _ => q) (bits t+1)
    (disjoint_diff _ _) (Subset.refl _) (fun _ _ => prior_sub _ _ _)
    (fun _ => zero_le_one)
    (fun i hi y => by rw [sep_pin]; exact hq i hi)
    (fun i hi y p => pin_update x y (mem_sdiff.mp hi).2 p)
    (fun _ _ _ _ => ⟨rfl,rfl⟩)
  simp only [one_mul] at he
  have hm : (S \ J).card ≤ t := by
    have := card_sdiff_add_card_eq_card hJ
    omega
  refine he.trans ((mul_le_of_le_one_left (pow_nonneg (rate_pos hh _).le _) ?_).trans
    (rate_power ht hm))
  refine (expect_le_expect (s := univ) (g := fun _ => (1:ℝ)) ?_).trans_eq
    (Fintype.expect_const 1)
  intro y _
  unfold mark
  split <;> norm_num

theorem pinned_cost (ht : 4 ≤ t) {k m : ℕ} (hm : m + k = t) (d q : ℕ) :
    edges m + (m:ℝ)*q - ((q:ℝ)+5/2+bits t)^2/2 ≤
      cost (t-1) k q (bits t+1) m d := by
  have he : (m:ℝ) + k = t := by exact_mod_cast hm
  rw [cost, edges_eq, edges_eq, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, ← he]
  nlinarith only [sq_nonneg ((m:ℝ)-d-((q:ℝ)+5/2+bits t))]

theorem cond_eq {V : Type} [Fintype V] (J : Finset I) (x : I → V) (f : (I → V) → ℝ) :
    condAvg J x f = 𝔼 y, f (pin J x y) := by
  unfold condAvg
  congr 1
  ext
  simp

def price (t m q : ℕ) : ℝ :=
  edges m + (m:ℝ)*q - ((q:ℝ)+5/2+bits t)^2/2

theorem pinned_bound (ht : 4 ≤ t) (hS : S.card = t) (hJ : J ⊆ S)
    (x : World I (t-1)) (hq : ∀ i ∈ S \ J, q ≤ sep false x J i) :
    condAvg J x (fun y => mark (clean y S)) ≤ two (2 - price t (S \ J).card q) := by
  let m := (S \ J).card
  have hm : m + J.card = t := (card_sdiff_add_card_eq_card hJ).trans hS
  apply le_of_mul_le_mul_right _ (two_pos (price t m q))
  rw [← two_add, sub_add_cancel, two_sq]
  refine le_trans ?_ (pinned_fee ht hS hJ x hq)
  rw [cond_eq, expect_mul]
  refine expect_le_expect fun y _ => ?_
  rw [fee, sdiff_union_of_subset hJ]
  exact mul_le_mul_of_nonneg_left (two_mono (pinned_cost ht hm _ _)) (mark_nonneg _)

theorem small_price (ht : 4 ≤ t) {k z m : ℕ} (hm : m + k = t) (hz : z ≤ k) :
    2 - price t m (k-z) ≤
      -edges t + (t:ℝ)*z + 256*((k:ℝ)^2 + (bits t)^2) := by
  have hb := bits_ge (show 2 ≤ t by omega)
  have hk : (z:ℝ) ≤ k := by exact_mod_cast hz
  have he : (m:ℝ) + k = t := by exact_mod_cast hm
  have hs : ((k:ℝ)-z+5/2+bits t)^2 ≤ 2*(k:ℝ)^2 + 32*(bits t)^2 := by
    refine (pow_le_pow_left₀ (by linarith) (show (k:ℝ)-z+5/2+bits t ≤ k + 4*bits t
      by linarith [Nat.cast_nonneg (α := ℝ) z]) 2).trans ?_
    nlinarith only [sq_nonneg ((k:ℝ)-4*bits t)]
  rw [price, edges_eq, edges_eq, Nat.cast_sub hz, ← he]
  nlinarith only [hs, sq_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) k,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) z),
    one_le_pow₀ hb (n := 2)]

theorem pair_price (ht : 4 ≤ t) {k m : ℕ} (hm : m + k = t) :
    2 - price t m 2 ≤
      -edges t + ((k:ℝ)-2)*t - (k:ℝ)^2/2 + 3*k/2 + 256*(bits t)^2 := by
  have hb := bits_ge (show 2 ≤ t by omega)
  have he : (m:ℝ) + k = t := by exact_mod_cast hm
  have hs : (2 + 5/2 + bits t)^2 ≤ (6 * bits t)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [price, edges_eq, edges_eq, Nat.cast_ofNat, ← he]
  nlinarith only [hs, one_le_pow₀ hb (n := 2)]

theorem one_small (ht : 4 ≤ t) (hS : S.card = t) (hJ : J ⊆ S)
    (x : World I (t-1)) :
    condAvg J x (fun y => mark (clean y S)) ≤
      two (-edges t + (t:ℝ)*defect x J + 256*((J.card:ℝ)^2 + (bits t)^2)) := by
  refine (pinned_bound ht hS hJ x (q := J.card - defect x J)
    (fun _ hi => sep_defect x (mem_sdiff.mp hi).2)).trans ?_
  exact two_mono (small_price ht ((card_sdiff_add_card_eq_card hJ).trans hS) (defect_le x J))

theorem one_pair (ht : 4 ≤ t) (hS : S.card = t) (hJ : J ⊆ S)
    (x : World I (t-1)) (he : e ⊆ J) (h₂ : e.card = 2) (h₀ : loss x e = 0) :
    condAvg J x (fun y => mark (clean y S)) ≤
      two (-edges t + ((J.card:ℝ)-2)*t - (J.card:ℝ)^2/2 +
        3*J.card/2 + 256*(bits t)^2) := by
  refine (pinned_bound ht hS hJ x (q := 2)
    (fun _ hi => sep_pair (mem_sdiff.mp hi).2 he h₂ h₀)).trans ?_
  exact two_mono (pair_price ht ((card_sdiff_add_card_eq_card hJ).trans hS))

end Ramsey.LayerRank
