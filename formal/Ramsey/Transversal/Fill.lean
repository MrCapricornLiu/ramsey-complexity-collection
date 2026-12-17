module
public import Ramsey.Transversal.FillGoal
public import Ramsey.Mass.Rect

/-! # Weighted completion from equal-size sublist tests

For each fixed sum of rectangles, choose the least costly K rows and
then the least costly K columns. The point mass cap makes that sublist
test a lower bound on the weighted test. The projected updates of
`Ramsey.Mass.Correct` then work with the product of the two distributions.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.Transversal
open Mass
namespace FillProof

variable {V : Type} [Fintype V] {p q : V → ℝ} {K T : ℕ}
  {H D : V → V → Prop} {δ : ℝ}

private def avg (p f : V → ℝ) : ℝ := ∑ x, p x * f x

private theorem avg_le (hp : Dist K p) {f g : V → ℝ} (h : ∀ x, f x ≤ g x) :
    avg p f ≤ avg p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp.2 x).1

private theorem avg_const (hp : Dist K p) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg, ← sum_mul, hp.1, one_mul]

private theorem avg_add (p f g : V → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

private theorem avg_sub (p f g : V → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

private theorem avg_neg (p f : V → ℝ) :
    avg p (fun x => -f x) = -avg p f := by
  simp only [avg, mul_neg, sum_neg_distrib]

private theorem avg_mul (p : V → ℝ) (c : ℝ) (f : V → ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem avg_comm (p q : V → ℝ) (f : V → V → ℝ) :
    avg p (fun x => avg q (f x)) = avg q (fun y => avg p (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Choose the K smallest values, breaking ties arbitrarily. -/
private theorem lowest (f : V → ℝ) (hK : K ≤ Fintype.card V) :
    ∃ s : Finset V, #s = K ∧ ∀ x ∈ s, ∀ y ∉ s, f x ≤ f y := by
  induction K with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, h⟩ := ih (Nat.le_of_succ_le hK)
    have lt : #s < #(univ : Finset V) := by rw [hs, card_univ]; exact hK
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨b, hb, hmin⟩ := sᶜ.exists_min_image f ⟨a, mem_compl.mpr ha⟩
    refine ⟨insert b s, by rw [card_insert_of_notMem (mem_compl.mp hb), hs], ?_⟩
    intro x hx y hy
    have hys : y ∉ s := fun h' => hy (mem_insert_of_mem h')
    rcases mem_insert.mp hx with rfl | hx
    · exact hmin _ (mem_compl.mpr hys)
    · exact h x hx y hys

/-- After subtracting the Kth value, the pointwise cap controls the lower
part, and all discarded terms in the upper part are nonnegative. -/
private theorem small_average (hK : 1 ≤ K) (hV : K ≤ Fintype.card V)
    (hp : Dist K p) (f : V → ℝ) :
    ∃ u : Fin K ↪ V, (𝔼 i, f (u i)) ≤ avg p f := by
  obtain ⟨s, hs, h⟩ := lowest f hV
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image f (card_pos.mp (hs.symm ▸ hK))
  let e : Fin K ≃ s := (Fintype.equivFinOfCardEq (by rwa [Fintype.card_coe])).symm
  let u : Fin K ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have eq (g : V → ℝ) : (𝔼 i, g (u i)) = ∑ x ∈ s, g x / K := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div]
    congr 1
    exact (e.sum_comp (fun x : s => g x)).trans (s.sum_attach g)
  have : NeZero K := ⟨Nat.ne_of_gt hK⟩
  refine ⟨u, (sub_le_sub_iff_right (f a)).mp ?_⟩
  calc
    _ = 𝔼 i, (f (u i) - f a) := by rw [expect_sub_distrib, Fintype.expect_const]
    _ = ∑ x ∈ s, (f x - f a) / K := eq (fun x => f x - f a)
    _ ≤ ∑ x ∈ s, p x * (f x - f a) := by
      refine sum_le_sum fun x hx => ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonpos_right (by simpa only [one_div] using (hp.2 x).2)
        (sub_nonpos.mpr (hmax x hx))
    _ ≤ avg p (fun x => f x - f a) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ hx =>
        mul_nonneg (hp.2 x).1 (sub_nonneg.mpr (h a ha x hx))
    _ = _ := by rw [avg_sub, avg_const hp]

/-- Select the rows first, then a single set of columns for those rows. -/
private theorem pair_average (hK : 1 ≤ K) (hV : K ≤ Fintype.card V)
    (hp : Dist K p) (hq : Dist K q) (f : V → V → ℝ) {c : ℝ}
    (h : ∀ u v : Fin K ↪ V, c ≤ 𝔼 i, 𝔼 j, f (u i) (v j)) :
    c ≤ avg p (fun x => avg q (f x)) := by
  obtain ⟨u, hu⟩ := small_average hK hV hp (fun x => avg q (f x))
  obtain ⟨v, hv⟩ := small_average hK hV hq (fun y => 𝔼 i, f (u i) y)
  refine (h u v).trans ?_
  rw [expect_comm]
  refine hv.trans ?_
  unfold avg at hu
  rw [expect_sum_comm] at hu
  simp_rw [← mul_expect] at hu
  exact hu

private theorem weighted_tests (hK : 1 ≤ K) (hV : K ≤ Fintype.card V)
    (hp : Dist K p) (hq : Dist K q) (ht : UniformTests H K T δ)
    (r : Fin T → Rect V) :
    -(δ/4 * T) ≤ avg p (fun x => avg q (fun y =>
      (2 * flag (H x y) - 1) * max (∑ i, rect (r i) x y) 0)) := by
  refine pair_average hK hV hp hq _ fun u v => ?_
  exact ht u v (fun i => ((r i).1 ∘ u, (r i).2 ∘ v))

/-- Choose a row sign from the weighted row sum, then keep columns
with nonnegative weighted signed sum. -/
private theorem cut {W : V → V → ℝ}
    (hp : Dist K p) (hq : Dist K q)
    (h : ∀ u : Rect V, avg p (fun x => avg q (fun y => rect u x y * (1 - W x y))) ≤ δ)
    (B : ℝ) (hB : 0 ≤ B) (f : V → ℝ) (hf : Box f B) :
    avg p (fun x => |avg q (fun y => f y * (W x y - 1))|) ≤ B*δ := by
  let a := fun x => avg q (fun y => f y * (W x y - 1))
  let r := fun x => decide (a x ≤ 0)
  let c := fun y => avg p (fun x => sign (r x) * (1 - W x y))
  let u : Rect V := (r, fun y => decide (0 ≤ c y))
  have h₁ (x : V) : |a x| = avg q (fun y => f y * (sign (r x) * (1 - W x y))) := by
    have eq (y : V) : f y * (sign (r x) * (1 - W x y)) =
        -sign (r x) * (f y * (W x y - 1)) := by ring
    simp_rw [eq, avg_mul]
    change |a x| = -sign (r x) * a x
    by_cases hx : a x ≤ 0
    · simp [r, sign, hx, abs_of_nonpos hx]
    · simp [r, sign, hx, abs_of_pos (not_le.mp hx)]
  have h₂ (y : V) : f y * c y ≤ B * avg p (fun x => rect u x y * (1 - W x y)) := by
    by_cases hy : 0 ≤ c y
    · simpa only [rect, u, decide_eq_true_eq, ite_eq_left hy] using
        (mul_le_mul_of_nonneg_right (hf y).2 hy)
    · simp only [rect, u, decide_eq_true_eq, ite_eq_right hy, zero_mul, avg_const hp, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hf y).1 (le_of_not_ge hy)
  change avg p (fun x => |a x|) ≤ B * δ
  simp_rw [h₁]
  rw [avg_comm]
  simp_rw [avg_mul]
  have h₃ := mul_le_mul_of_nonneg_left (h u) hB
  rw [avg_comm, ← avg_mul] at h₃
  exact (avg_le hq h₂).trans h₃

private def feasible (D : V → V → Prop) (R : V → V → ℝ) : Prop :=
  ∀ x y, 0 ≤ R x y ∧ R x y ≤ 1 - flag (D x y)

private theorem nonneg_flag (A : Prop) : 0 ≤ flag A := by
  unfold flag
  split <;> norm_num

omit [Fintype V] in
private theorem zero_ok (D : V → V → Prop) : feasible D (fun _ _ => 0) := by
  intro x y
  unfold flag
  split <;> norm_num

private theorem clip_sq {a r z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ a) :
    (max 0 (min a z) - r)^2 ≤ (z-r)^2 := by
  rcases le_total z 0 with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    nlinarith
  rcases le_total a z with h'|h'
  · rw [min_eq_left h', max_eq_right (hr.trans hr')]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rw [min_eq_right h', max_eq_right h]

/-- One clipped step, measured against any fixed feasible comparator. -/
private theorem update (hp : Dist K p) (hq : Dist K q) (hδ : 0 < δ)
    {R : V → V → ℝ} {u : Rect V}
    (hu : δ < avg p (fun x => avg q (fun y => rect u x y * (flag (D x y) - R x y)))) :
    ∃ R' : V → V → ℝ, feasible D R' ∧ ∀ P, feasible D P →
      avg p (fun x => avg q (fun y => (R' x y - P x y)^2)) ≤
      avg p (fun x => avg q (fun y => (R x y - P x y)^2)) - δ^2 +
        2*δ * avg p (fun x => avg q (fun y => rect u x y * (flag (D x y) - P x y))) := by
  let R' := fun x y => max 0 (min (1-flag (D x y)) (R x y + δ*rect u x y))
  refine ⟨R', fun x y => ⟨le_max_left _ _, max_le ((zero_ok D x y).2) (min_le_left _ _)⟩, ?_⟩
  intro P hP
  have h₁ (x y : V) : (R' x y - P x y)^2 ≤
      (R x y - P x y)^2 + δ^2 - 2*δ * (rect u x y * (flag (D x y) - R x y)) +
        2*δ * (rect u x y * (flag (D x y) - P x y)) := by
    refine le_trans (clip_sq (hP x y).1 (hP x y).2) ?_
    have h₂ := mul_le_mul_of_nonneg_left (rect_sq u x y) (sq_nonneg δ)
    linarith only [h₂]
  have hm := avg_le hp fun x => avg_le hq (h₁ x)
  simp only [avg_add, avg_sub, avg_mul, avg_const hp, avg_const hq] at hm
  linarith only [hm, mul_le_mul_of_nonneg_left hu.le hδ.le]

private theorem many (hp : Dist K p) (hq : Dist K q) (hδ : 0 < δ)
    (hn : ¬Nonempty (Fill D p q δ)) (t : ℕ) :
    ∃ (u : Fin t → Rect V) (R : V → V → ℝ), feasible D R ∧ ∀ P, feasible D P →
      avg p (fun x => avg q (fun y => (R x y - P x y)^2)) ≤
      1 - (t:ℝ)*δ^2 + 2*δ * avg p (fun x => avg q (fun y =>
        (∑ i, rect (u i) x y) * (flag (D x y) - P x y))) := by
  induction t with
  | zero =>
    refine ⟨Fin.elim0, _, zero_ok D, fun P hP => ?_⟩
    have ht (x y : V) : (0 - P x y)^2 ≤ (1:ℝ) := by
      have h := (hP x y).2.trans (sub_le_self 1 (nonneg_flag _))
      nlinarith [(hP x y).1]
    have he := avg_le hp fun x => avg_le hq (ht x)
    simpa [avg_const hp, avg_const hq] using he
  | succ t ih =>
    obtain ⟨u, R, hR, h⟩ := ih
    have hx : ¬∀ v : Rect V,
        avg p (fun x => avg q (fun y => rect v x y * (flag (D x y) - R x y))) ≤ δ := by
      intro hw
      refine hn ⟨fun x y => 1-flag (D x y)+R x y, R, fun x y => (hR x y).1,
        fun x y => (hR x y).2, fun _ _ => rfl, cut hp hq ?_⟩
      intro v
      simpa only [show ∀ x y, 1-(1-flag (D x y)+R x y) = flag (D x y)-R x y by
        intros; ring] using hw v
    obtain ⟨v, hv⟩ := not_forall.mp hx
    obtain ⟨R', hr', hs⟩ := update hp hq hδ (lt_of_not_ge hv)
    refine ⟨Fin.cons v u, R', hr', fun P hP => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_mul, avg_add, Nat.cast_add,
      Nat.cast_one]
    linarith only [hs P hP, h P hP]

end FillProof

open FillProof

/-- Weighted completion at the same step size and iteration count as
the uniform rectangle tests. -/
theorem fill : FillGoal := by
  intro V _ H D K T δ hK hV hδ hT ht hd p q hp hq
  by_contra hn
  obtain ⟨u, R, _, hm⟩ := many hp hq hδ hn T
  let S := fun x y => ∑ i, rect (u i) x y
  let P := fun x y => if 0 ≤ S x y then 1-flag (D x y) else 0
  have hP : feasible D P := by
    intro x y
    unfold P
    split
    · exact ⟨(zero_ok D x y).2, le_rfl⟩
    · exact zero_ok D x y
  have hxy (x y : V) : S x y * (flag (D x y) - P x y) ≤
      - ((2*flag (H x y) - 1)*max (S x y) 0) := by
    by_cases h : 0 ≤ S x y
    · rw [max_eq_left h]
      by_cases hx : D x y
      · simp [P, flag, h, hx, hd x y hx]
      · by_cases hy : H x y <;> simp [P, flag, h, hx, hy]
        linarith
    · rw [max_eq_right (le_of_not_ge h)]
      simp only [P, ite_eq_right h, sub_zero, mul_zero, neg_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (nonneg_flag _)
  have he := avg_le hp fun x => avg_le hq (hxy x)
  simp_rw [avg_neg] at he
  have hw : avg p (fun x => avg q (fun y => S x y * (flag (D x y) - P x y))) ≤ δ/4 * T :=
    he.trans (neg_le.mpr (weighted_tests hK hV hp hq ht u))
  have hsq : 0 ≤ avg p (fun x => avg q (fun y => (R x y - P x y)^2)) :=
    sum_nonneg fun x _ => mul_nonneg (hp.2 x).1 (sum_nonneg fun y _ =>
      mul_nonneg (hq.2 y).1 (sq_nonneg _))
  have hx := hsq.trans (hm P hP)
  change 0 ≤ 1 - (T:ℝ)*δ^2 +
    2*δ * avg p (fun x => avg q (fun y => S x y * (flag (D x y) - P x y))) at hx
  linarith only [hx, hT, mul_le_mul_of_nonneg_left hw hδ.le]

end Ramsey.Transversal
