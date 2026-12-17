module
public import Ramsey.Mass.Rect
public import Ramsey.Retention

@[expose] public section

/-! # Projected updates on the allowed cells

If the current weights fail a signed rectangle test, move toward that
rectangle and clip to the allowed interval. Compare every update with any
fixed admissible table. At the end the positive part of the accumulated
rectangle is the only test needed against the original graph.
-/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

variable {V : Type} [Fintype V] [Nonempty V] {H D : V → V → Prop} {δ : ℝ}

private def feasible (D : V → V → Prop) (R : V → V → ℝ) : Prop :=
  ∀ x y, 0 ≤ R x y ∧ R x y ≤ 1 - flag (D x y)

omit [Fintype V] [Nonempty V] in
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
  · rw [min_eq_left h',max_eq_right (hr.trans hr')]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rw [min_eq_right h',max_eq_right h]

private theorem update (hδ : 0 < δ) {R : V → V → ℝ} {u : Rect V}
    (hu : δ < 𝔼 x, 𝔼 y, rect u x y * (flag (D x y) - R x y)) :
    ∃ R' : V → V → ℝ, feasible D R' ∧ ∀ P, feasible D P →
      (𝔼 x, 𝔼 y, (R' x y - P x y)^2) ≤
      (𝔼 x, 𝔼 y, (R x y - P x y)^2) - δ^2 +
        2*δ * (𝔼 x, 𝔼 y, rect u x y * (flag (D x y) - P x y)) := by
  let R' := fun x y => max 0 (min (1-flag (D x y)) (R x y + δ*rect u x y))
  refine ⟨R',fun x y => ⟨le_max_left _ _,max_le ((zero_ok D x y).2) (min_le_left _ _)⟩,?_⟩
  intro P hP
  have h₁ (x y : V) : (R' x y - P x y)^2 ≤
      (R x y - P x y)^2 + δ^2 - 2*δ * (rect u x y * (flag (D x y) - R x y)) +
        2*δ * (rect u x y * (flag (D x y) - P x y)) := by
    refine le_trans (clip_sq (hP x y).1 (hP x y).2) ?_
    have h₂ := mul_le_mul_of_nonneg_left (rect_sq u x y) (sq_nonneg δ)
    linarith only [h₂]
  have hm := expect_le_expect (s:=univ) fun x _ => expect_le_expect (s:=univ) fun y _ => h₁ x y
  simp only [expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left hu.le hδ.le]

private theorem many (hδ : 0 < δ) (hn : ¬Nonempty (Patch D δ)) (t : ℕ) :
    ∃ (u : Fin t → Rect V) (R : V → V → ℝ), feasible D R ∧ ∀ P, feasible D P →
      (𝔼 x, 𝔼 y, (R x y - P x y)^2) ≤
      1 - (t:ℝ)*δ^2 + 2*δ * (𝔼 x, 𝔼 y, (∑ i, rect (u i) x y) * (flag (D x y) - P x y)) := by
  induction t with
  | zero =>
    refine ⟨Fin.elim0,_,zero_ok D,fun P hP => ?_⟩
    have ht (x y : V) : (0 - P x y)^2 ≤ (1:ℝ) := by
      have h := (hP x y).2.trans (sub_le_self 1 (flag_nonnegative _))
      nlinarith [(hP x y).1]
    have he := expect_le_expect (s:=univ) fun x _ => expect_le_expect (s:=univ) fun y _ => ht x y
    simpa using he
  | succ t ih =>
    obtain ⟨u,R,hR,h⟩ := ih
    have hx : ¬∀ v : Rect V, (𝔼 x, 𝔼 y, rect v x y * (flag (D x y) - R x y)) ≤ δ := by
      intro hw
      refine hn ⟨fun x y => 1-flag (D x y)+R x y, R, fun x y => (hR x y).1,
        fun x y => (hR x y).2, fun _ _ => rfl, cut_of_rect ?_⟩
      intro v
      simpa only [show ∀ x y, 1-(1-flag (D x y)+R x y) = flag (D x y)-R x y by
        intros; ring] using hw v
    obtain ⟨v,hv⟩ := not_forall.mp hx
    obtain ⟨R',hr',hs⟩ := update hδ (lt_of_not_ge hv)
    refine ⟨Fin.cons v u,R',hr',fun P hP => ?_⟩
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_mul,expect_add_distrib,Nat.cast_add,
      Nat.cast_one]
    linarith only [hs P hP,h P hP]

theorem Pseudo.correct {T : ℕ} (hh : Pseudo H δ T)
    (hδ : 0 < δ) (hT : 2 < (T:ℝ)*δ^2) : Correctable H δ := by
  intro D hd
  by_contra hn
  obtain ⟨u,R,_,hm⟩ := many hδ hn T
  let S := fun x y => ∑ i, rect (u i) x y
  let P := fun x y => if 0 ≤ S x y then 1-flag (D x y) else 0
  have hp : feasible D P := by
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
      · simp [P,flag,h,hx,hd x y hx]
      · by_cases hy : H x y <;> simp [P,flag,h,hx,hy]
        linarith
    · rw [max_eq_right (le_of_not_ge h)]
      simp only [P,ite_eq_right h,sub_zero,mul_zero,neg_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (flag_nonnegative _)
  have he := expect_le_expect (s:=univ) fun x _ => expect_le_expect (s:=univ) fun y _ => hxy x y
  simp_rw [expect_neg_distrib] at he
  have ht : (𝔼 x, 𝔼 y, S x y * (flag (D x y) - P x y)) ≤ δ/4 * T :=
    he.trans (neg_le.mpr (hh u))
  have hp' : 0 ≤ 𝔼 x, 𝔼 y, (R x y - P x y)^2 :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have hx := hp'.trans (hm P hp)
  change 0 ≤ 1 - (T:ℝ)*δ^2 + 2*δ * (𝔼 x, 𝔼 y, S x y * (flag (D x y) - P x y)) at hx
  linarith only [hx,hT,mul_le_mul_of_nonneg_left ht hδ.le]

end Ramsey.Mass
