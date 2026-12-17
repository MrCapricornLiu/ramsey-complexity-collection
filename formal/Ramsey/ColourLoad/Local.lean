module
public import Ramsey.ColourLoad.Tower

/-! # Finite local lemma proved by induction on the conditioning set -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards Ramsey.Triangular
namespace Ramsey.ColourLoad

section
theorem mark_unit (P : Prop) : mark P ≤ 1 := by by_cases h : P <;> simp [h]

theorem mark_cover {I : Type} (F : Finset I) {P : Prop} (Q : I → Prop)
    (h : P → ∃ i ∈ F, Q i) : mark P ≤ ∑ i ∈ F, mark (Q i) := by
  by_cases hp : P
  · obtain ⟨i,hi,hq⟩ := h hp
    exact (mark_mono (fun _ => hq)).trans
      (single_le_sum (f:=fun i => mark (Q i)) (fun _ _ => mark_nonneg _) hi)
  rw [mark_not hp]
  exact sum_nonneg fun _ _ => mark_nonneg _

variable {I X : Type}

def Avoid (B : I → X → Prop) (F : Finset I) (x : X) : Prop := ∀ j ∈ F, ¬ B j x

variable [Fintype X]

def surviving (B : I → X → Prop) (F : Finset I) : ℝ :=
  𝔼 x, mark (Avoid B F x)

def contact (B : I → X → Prop) (F : Finset I) (i : I) : ℝ :=
  𝔼 x, mark (B i x ∧ Avoid B F x)

theorem surviving_nn (B : I → X → Prop) (F : Finset I) : 0 ≤ surviving B F :=
  expect_nonneg fun _ _ => mark_nonneg _

theorem contact_mono (B : I → X → Prop) {F R : Finset I} (hs : R ⊆ F) (i : I) :
    contact B F i ≤ contact B R i :=
  expect_le_expect fun _ _ =>
    mark_mono (fun h => ⟨h.1,fun _ hj => h.2 _ (hs hj)⟩)

theorem surviving_diff [DecidableEq I] (B : I → X → Prop) {F R : Finset I} :
    surviving B R ≤ surviving B F + ∑ j ∈ F \ R, contact B R j := by
  have he (x : X) : mark (Avoid B R x) ≤
      mark (Avoid B F x) + ∑ j ∈ F \ R, mark (B j x ∧ Avoid B R x) := by
    by_cases hf : Avoid B F x
    · exact le_add_of_le_of_nonneg (mark_mono (fun _ => hf))
        (sum_nonneg fun _ _ => mark_nonneg _)
    rw [mark_not hf,zero_add]
    apply mark_cover
    intro hr
    unfold Avoid at hf
    push Not at hf
    obtain ⟨j,hj,hb⟩ := hf
    exact ⟨j,mem_sdiff.mpr ⟨hj,fun hm => hr _ hm hb⟩,hb,hr⟩
  apply le_trans (expect_le_expect fun x _ => he x)
  rw [expect_add_distrib,expect_sum_comm]
  exact le_rfl

theorem surviving_insert [DecidableEq I] (B : I → X → Prop) (i : I) (F : Finset I) :
    surviving B (insert i F) = surviving B F - contact B F i := by
  rw [surviving,surviving,contact,← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  by_cases h : B i x <;> simp [Avoid,h]

end

section
variable {I X J : Type} [Fintype X]

structure Sparse (B : I → X → Prop) (D : I → Finset J) (p : I → ℝ)
    (A : Finset I) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  small : ∀ i ∈ A, p i ≤ 1/4
  around : ∀ i ∈ A, (∑ j ∈ A.filter (fun j => ¬ Disjoint (D i) (D j)), p j) ≤ 1/4
  apart : ∀ i ∈ A, ∀ R : Finset I, R ⊆ A → (∀ j ∈ R, Disjoint (D i) (D j)) →
    contact B R i ≤ p i * surviving B R

variable {B : I → X → Prop} {D : I → Finset J} {p : I → ℝ} {A : Finset I} [DecidableEq I]

theorem Sparse.reduce (h : Sparse B D p A) {F : Finset I} (hs : F ⊆ A) {i : I} (hi : i ∈ A)
    (ih : ∀ R : Finset I, R.card < F.card → R ⊆ A → ∀ j ∈ A, j ∉ R →
      contact B R j ≤ 2 * p j * surviving B R) :
    contact B F i ≤ 2 * p i * surviving B F := by
  let R := F.filter fun j => Disjoint (D i) (D j)
  have hr : R ⊆ F := filter_subset _ _
  have ha := hr.trans hs
  have he := (contact_mono B hr i).trans
    (h.apart i hi R ha fun _ hj => (mem_filter.mp hj).2)
  have hh : surviving B R ≤ 2 * surviving B F := by
    by_cases hrf : R = F
    · rw [hrf]
      linarith [surviving_nn B F]
    have hlt := card_lt_card (show R ⊂ F from ⟨hr,fun sub => hrf (Subset.antisymm hr sub)⟩)
    have hsub : F \ R ⊆ A.filter (fun j => ¬ Disjoint (D i) (D j)) := by
      intro j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      exact mem_filter.mpr ⟨hs hj,fun hd => hn (mem_filter.mpr ⟨hj,hd⟩)⟩
    have hsum : (∑ j ∈ F \ R, p j) ≤ 1/4 := by
      apply le_trans _ (h.around i hi)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => h.nonneg _)
    have hn : (∑ j ∈ F \ R, contact B R j) ≤ 1/2 * surviving B R := by
      apply le_trans (sum_le_sum fun j hj =>
        ih R hlt ha j (hs (mem_sdiff.mp hj).1) (mem_sdiff.mp hj).2)
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (by linarith) (surviving_nn _ _)
    linarith [surviving_diff (F:=F) (R:=R) B]
  apply le_trans he
  rw [mul_comm (2:ℝ) (p i),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (h.nonneg i)

end

section
variable {I X J : Type} [Fintype X] {B : I → X → Prop}
    {D : I → Finset J} {p : I → ℝ} {A : Finset I} [DecidableEq I]

theorem Sparse.contact_bound (h : Sparse B D p A) (F : Finset I) (hs : F ⊆ A)
    {i : I} (hi : i ∈ A) : contact B F i ≤ 2 * p i * surviving B F := by
  have aux (k : ℕ) : ∀ R : Finset I, R.card = k → R ⊆ A → ∀ j ∈ A,
      contact B R j ≤ 2 * p j * surviving B R := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro R hk hr j hj
      exact h.reduce hr hj fun U hu ha m hm _ => ih _ (hu.trans_eq hk) U rfl ha m hm
  exact aux _ F rfl hs i hi

variable [Nonempty X]

theorem Sparse.positive (h : Sparse B D p A) (F : Finset I) (hs : F ⊆ A) :
    0 < surviving B F := by
  induction F using Finset.induction_on with
  | empty => simp [surviving,Avoid]
  | insert i F _ ih =>
    obtain ⟨hi,hf⟩ := insert_subset_iff.mp hs
    have hh := h.contact_bound F hf hi
    have hn : 2*p i ≤ 1/2 := by linarith [h.small i hi]
    have hp := ih hf
    rw [surviving_insert]
    exact sub_pos.mpr (hh.trans_lt (mul_lt_of_lt_one_left hp (by linarith)))

theorem Sparse.exists_avoid (h : Sparse B D p A) : ∃ x, Avoid B A x := by
  by_contra! hn
  have hh := h.positive A (Subset.refl _)
  simp only [surviving,fun x => mark_not (hn x),Fintype.expect_const,lt_self_iff_false] at hh

end

section
variable {I J V : Type} [Fintype J] [Fintype V] [Nonempty V] [DecidableEq J]
    {B : I → (J → V) → Prop} {D : I → Finset J} {p : I → ℝ} {A : Finset I}

theorem independent_family (hB : ∀ i ∈ A, Reads (D i) (fun x => mark (B i x)))
    (hp : ∀ i ∈ A, (𝔼 x, mark (B i x)) ≤ p i) (i : I) (hi : i ∈ A)
    (R : Finset I) (hs : R ⊆ A) (hd : ∀ j ∈ R, Disjoint (D i) (D j)) :
    contact B R i ≤ p i * surviving B R := by
  have he (x y : J → V) : mark (Avoid B R (pin (D i) x y)) = mark (Avoid B R y) := by
    have he' (j : I) (hj : j ∈ R) : B j (pin (D i) x y) ↔ B j y := by
      have hh := hB j (hs hj) (pin (D i) x y) y (fun k hk => by
        have hn : k ∉ D i := fun hm => disjoint_left.mp (hd j hj) hm hk
        simp [pin,hn])
      by_cases h : B j (pin (D i) x y) <;> by_cases h' : B j y <;>
        simp [h,h'] at hh ⊢
    exact congrArg mark (propext (forall_congr' fun j =>
      forall_congr' fun hj => not_congr (he' j hj)))
  simp only [contact,mark_and]
  rw [avg_separate (hB i hi) he]
  exact mul_le_mul_of_nonneg_right (hp i hi) (surviving_nn _ _)

end

section
theorem around_from_coords {I J : Type} {p : I → ℝ} (A : Finset I) (D : I → Finset J)
    (hp : ∀ i, 0 ≤ p i) (i : I) {c : ℝ}
    (hc : ∀ e ∈ D i, (∑ j ∈ A, mark (e ∈ D j) * p j) ≤ c) :
    (∑ j ∈ A.filter (fun j => ¬ Disjoint (D i) (D j)), p j) ≤ (D i).card * c := by
  have he (j : I) :
      (if ¬ Disjoint (D i) (D j) then p j else 0) ≤ ∑ e ∈ D i, mark (e ∈ D j) * p j := by
    have h := mark_cover (D i) (fun e => e ∈ D j) (not_disjoint_iff (s:=D i) (t:=D j)).mp
    rw [← sum_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right h (hp _))
    by_cases hd : Disjoint (D i) (D j) <;> simp [hd]
  rw [sum_filter]
  apply le_trans (sum_le_sum fun j _ => he j)
  rw [Finset.sum_comm]
  apply le_trans (sum_le_sum hc)
  rw [sum_const,nsmul_eq_mul]

end



end Ramsey.ColourLoad
