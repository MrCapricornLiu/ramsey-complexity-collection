module
public import Ramsey.LayerRank.Direction

/-! # Paying for rank increments and stalls in one exposure -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} {h k q m d : ℕ}

/-- The product of inverse step probabilities, with a discount of L bits
on each failure of the rank to increase. Here d of the m steps grew. -/
def cost (h k q : ℕ) (L : ℝ) (m d : ℕ) : ℝ :=
  edges d + (d:ℝ)*q + ((m:ℝ)-d)*((h:ℝ)-k-1-L)

@[simp] theorem cost_zero (h k q : ℕ) (L : ℝ) : cost h k q L 0 0 = 0 := by
  simp [cost]

theorem cost_grow (h k q : ℕ) (L : ℝ) (m d : ℕ) :
    cost h k q L (m+1) (d+1) = cost h k q L m d + ↑(d+q) := by
  unfold cost
  rw [edges_succ]
  push_cast
  ring

theorem cost_stall (h k q : ℕ) (L : ℝ) (m d : ℕ) :
    cost h k q L (m+1) d = cost h k q L m d + ((h:ℝ) - k - 1 - L) := by
  unfold cost
  push_cast
  ring

theorem split_cost (P H : Prop) (h k q : ℕ) (L : ℝ) (m d : ℕ) :
    mark P * two (cost h k q L (m+1) (if H then d else d+1)) =
      two (cost h k q L m d) *
        (mark (P ∧ ¬ H) * two ↑(d+q) + mark (P ∧ H) * two ((h:ℝ)-k-1-L)) := by
  by_cases hh : H
  · simp only [hh, ↓reduceIte, not_true_eq_false, and_false, and_true, mark_not not_false,
      zero_mul, zero_add, cost_stall, two_add]
    ring
  · simp only [hh, ↓reduceIte, not_false_eq_true, and_false, and_true, mark_not not_false,
      zero_mul, add_zero, cost_grow, two_add]
    ring

theorem exposure_rates (h k q d : ℕ) (L : ℝ) :
    adjust h * two (-(↑(d+q) : ℝ)) * two ↑(d+q) +
      adjust h * two ((k:ℝ) + 1 - h) * two ((h:ℝ)-k-1-L) = rate h L := by
  rw [mul_assoc, ← two_add, neg_add_cancel, two_zero, mul_one,
    mul_assoc, ← two_add, show (k:ℝ) + 1 - h + ((h:ℝ)-k-1-L) = -L by ring]
  unfold rate
  ring

variable [LinearOrder I] {c : Bool} {A C J : Finset I} {i : I}

theorem fits_rate (hh : 0 < h) (x : World I h) (A : Finset I)
    (hc : prior c J i ⊆ C) (hq : q ≤ sep c x J i) (L : ℝ) :
    (𝔼 p : Cell h 0, mark (fits (lead c x) (mate c x) (A ∪ prior c J i) (later c J i) p) *
      two (cost h C.card q L (A.card+1) (if p.u ∈ space (lead c x) (A ∪ C)
        then gain (lead c x) A C else gain (lead c x) A C + 1))) ≤
      two (cost h C.card q L A.card (gain (lead c x) A C)) * rate h L := by
  simp_rw [split_cost, ← mul_expect, expect_add_distrib, ← expect_mul]
  refine mul_le_mul_of_nonneg_left ?_ (two_nn _)
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (fits_growth hh x A hc hq) (two_nn _))
    (mul_le_mul_of_nonneg_right (fits_stall hh x c i A C J) (two_nn _))).trans_eq
      (exposure_rates _ _ _ _ _)

def fee (c : Bool) (A C J : Finset I) (q : ℕ) (L : ℝ) (x : World I h) : ℝ :=
  mark (clean x (A ∪ J)) * two (cost h C.card q L A.card (gain (lead c x) A C))

@[simp] theorem fee_empty (c : Bool) (C J : Finset I) (q : ℕ) (L : ℝ) (x : World I h) :
    fee c ∅ C J q L x = mark (clean x J) := by
  simp [fee]

theorem fee_insert (hh : 0 < h) (x : World I h)
    (ha : ∀ j ∈ A, before c j i) (hi : i ∉ J) (hC : C ⊆ J)
    (hc : prior c J i ⊆ C) (hq : q ≤ sep c x J i) (L : ℝ) :
    (𝔼 p, fee c (insert i A) C J q L (update x i p)) ≤ fee c A C J q L x * rate h L := by
  have hA : i ∉ A := fun hx => before_ne (ha i hx) rfl
  have hj : i ∉ A ∪ J := fun hx => (mem_union.mp hx).elim hA hi
  have hm : i ∉ A ∪ C := fun hx => (mem_union.mp hx).elim hA (fun e => hi (hC e))
  let d := gain (lead c x) A C
  let F (p : Cell h 0) :=
    mark (fits (lead c x) (mate c x) (A ∪ prior c J i) (later c J i) p) *
      two (cost h C.card q L (A.card+1)
        (if p.u ∈ space (lead c x) (A ∪ C) then d else d+1))
  have hp (p : Cell h 0) : fee c (insert i A) C J q L (update x i p) ≤
      mark (clean x (A ∪ J)) * F (turn c p) := by
    unfold fee F
    rw [gain_update c x p hm, insert_union, card_insert_of_notMem hA, ← mul_assoc, ← mark_and]
    exact mul_le_mul_of_nonneg_right
      (mark_mono fun he => ⟨clean_erase x p hj he, clean_fits x p ha he⟩) (two_nn _)
  refine (expect_le_expect fun p _ => hp p).trans ?_
  rw [← mul_expect, Fintype.expect_equiv (turn c) (fun p => F (turn c p)) F (fun _ => rfl),
    fee, mul_assoc]
  exact mul_le_mul_of_nonneg_left (fits_rate hh x A hc hq L) (mark_nonneg _)

/-- Sequential resampling in either order. Only the last input of each
intermediate set needs a conditional estimate. -/
theorem sequential [Fintype I] {V : Type} [Fintype V] [Nonempty V]
    (c : Bool) (A : Finset I) (F : Finset I → (I → V) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (step : ∀ i ∈ A, ∀ T ⊆ A, (∀ j ∈ T, before c j i) → ∀ x : I → V,
      (𝔼 p, F (insert i T) (update x i p)) ≤ F T x * r) :
    (𝔼 x, F A x) ≤ (𝔼 x, F ∅ x) * r^A.card := by
  suffices H : ∀ T ⊆ A, (𝔼 x, F T x) ≤ (𝔼 x, F ∅ x) * r^T.card from H A (Subset.refl _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with he | he
    · subst T
      simp
    obtain ⟨i,hi,hbefore⟩ := last_in c T he
    have hs := Subset.trans (erase_subset i T) hT
    have hprev := ih (T.erase i) (erase_ssubset hi) hs
    have hp := expect_le_expect (s := univ) fun x _ => step i (hT hi) (T.erase i) hs hbefore x
    rw [insert_erase hi, ← avg_update, ← expect_mul] at hp
    rw [← card_erase_add_one hi, pow_succ, ← mul_assoc]
    exact hp.trans (mul_le_mul_of_nonneg_right hprev hr)

/-- The charge and the lower bound on the rank at each cut may depend
on all the fixed labels. They stay unchanged at every resampled slot. -/
theorem expose [Fintype I] (hh : 0 < h) (c : Bool) (A C J : Finset I)
    (Y : World I h → World I h) (B : World I h → ℝ) (q : World I h → ℕ) (L : ℝ)
    (hAJ : Disjoint A J) (hC : C ⊆ J) (hc : ∀ i ∈ A, prior c J i ⊆ C)
    (hB : ∀ x, 0 ≤ B x) (hq : ∀ i ∈ A, ∀ x, q x ≤ sep c (Y x) J i)
    (hY : ∀ i ∈ A, ∀ x p, Y (update x i p) = update (Y x) i p)
    (hfix : ∀ i ∈ A, ∀ x p, B (update x i p) = B x ∧ q (update x i p) = q x) :
    (𝔼 x, B x * fee c A C J (q x) L (Y x)) ≤
      (𝔼 x, B x * mark (clean (Y x) J)) * rate h L ^ A.card := by
  have := cells_nonempty h 0 hh
  let F (T : Finset I) (x : World I h) := B x * fee c T C J (q x) L (Y x)
  have step (i : I) (hi : i ∈ A) (T : Finset I) (_ : T ⊆ A)
      (ht : ∀ j ∈ T, before c j i) (x : World I h) :
      (𝔼 p, F (insert i T) (update x i p)) ≤ F T x * rate h L := by
    have hne : i ∉ J := fun hj => disjoint_left.mp hAJ hi hj
    simp only [F, hY i hi x, (hfix i hi x _).1, (hfix i hi x _).2, ← mul_expect]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (fee_insert hh (Y x) ht hne hC (hc i hi) (hq i hi x) L) (hB x)
  simpa only [F, fee_empty] using sequential c A F (rate_pos hh L).le step

end Ramsey.LayerRank
