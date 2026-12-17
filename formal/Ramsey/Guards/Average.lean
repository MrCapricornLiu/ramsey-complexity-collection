module
public import Ramsey.Guards.Goal

/-! # Finite averages and coordinate resampling -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical BigOperators
namespace Ramsey.Guards

def mark (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem mark_of {P : Prop} (h : P) : mark P = 1 := ite_eq_left h
@[simp] theorem mark_not {P : Prop} (h : ¬P) : mark P = 0 := ite_eq_right h
theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

theorem mark_and (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases h : P <;> simp [h, mark]

theorem mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · rw [mark_of hp, mark_of (h hp)]
  · rw [mark_not hp]
    exact mark_nonneg _

variable {I V : Type} [Fintype I] [Fintype V]

theorem mark_all (P : I → Prop) : mark (∀ i, P i) = ∏ i, mark (P i) := by
  by_cases h : ∀ i, P i
  · simp [h]
  rw [mark_not h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (mark_not hi)).symm

theorem mark_sum (P : I → Prop) : ∑ i, mark (P i) = (Fintype.card {i // P i} : ℝ) := by
  rw [Fintype.card_subtype]
  simp only [mark, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem mark_union {c : ℝ} (Q : V → Prop) (P : I → V → Prop)
    (h : ∀ x, Q x → ∃ i, P i x) (hp : ∀ i, (𝔼 x, mark (P i x)) ≤ c) :
    (𝔼 x, mark (Q x)) ≤ (Fintype.card I : ℝ) * c := by
  calc
    _ ≤ 𝔼 x, ∑ i, mark (P i x) := by
      refine expect_le_expect fun x _ => ?_
      by_cases hx : Q x
      · obtain ⟨i,hi⟩ := h x hx
        exact (mark_mono (fun _ => hi)).trans
          (single_le_sum (f := fun i => mark (P i x)) (fun _ _ => mark_nonneg _) (mem_univ i))
      · rw [mark_not hx]
        exact sum_nonneg fun _ _ => mark_nonneg _
    _ = ∑ i, 𝔼 x, mark (P i x) := expect_sum_comm _ _ _
    _ ≤ ∑ _i : I, c := sum_le_sum fun i _ => hp i
    _ = _ := by simp

theorem avg_product [DecidableEq I] (f : I → V → ℝ) :
    (𝔼 x : I → V, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib,
    Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow, prod_const, card_univ]

theorem avg_update [DecidableEq I] [Nonempty V] (i : I) (f : (I → V) → ℝ) :
    (𝔼 x : I → V, f x) = 𝔼 x : I → V, 𝔼 y, f (update x i y) := by
  let swap : (I → V) × V → (I → V) × V := fun p => (update p.1 i p.2, p.1 i)
  have inv : Involutive swap := by
    rintro ⟨x,y⟩
    simp [swap]
  have eq := Fintype.expect_equiv inv.toPerm
    (fun p : (I → V) × V => f (update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  simp only [← univ_product_univ, expect_product, Fintype.expect_const] at eq
  exact eq.symm

theorem avg_restrict [DecidableEq I] [Nonempty V] {Z : Type} [Fintype Z]
    (e : I ↪ Z) (f : (I → V) → ℝ) :
    (𝔼 x : Z → V, f (x ∘ e)) = 𝔼 b, f b := by
  let A := Set.range e
  let relabel : (A → V) ≃ (I → V) :=
    Equiv.arrowCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl V)
  let split : (Z → V) ≃ (I → V) × (↥(Aᶜ) → V) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => V)).trans
      (Equiv.prodCongr relabel (Equiv.refl _))
  trans 𝔼 p : (I → V) × (↥(Aᶜ) → V), f p.1
  · exact Fintype.expect_equiv split _ _ fun _ => rfl
  rw [← univ_product_univ, expect_product]
  simp


end Ramsey.Guards
