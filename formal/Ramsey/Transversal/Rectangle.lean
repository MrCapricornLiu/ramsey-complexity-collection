module
public import Ramsey.Transversal.Incidence

/-! # Label rectangles and outgoing cost -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Layer

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d R : ℕ}
  {c ε δ t σ a A : ℝ}

lemma flags_card {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    (∑ i, flag (p i)) = (#{i | p i}:ℝ) := by
  have h : ∀ j, flag (p j) = (if p j then (1:ℝ) else 0) := by
    intro j; by_cases hb : p j <;> simp [flag,hb]
  simp_rw [h]
  rw [← sum_filter]
  simp

lemma flags_card_le {X : Type} [Fintype X] (B : Finset X) (p : X → Prop)
    (h : ∀ i, p i → i ∈ B) : (∑ i, flag (p i)) ≤ (B.card:ℝ) := by
  rw [flags_card]
  exact_mod_cast card_le_card (fun i hi => h i (mem_filter.mp hi).2)

lemma share_range [Nonempty V] (B : Finset V) : 0 ≤ share B ∧ share B ≤ 1 :=
  ⟨by unfold share; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast B.card_le_univ)⟩

lemma rectangle [Nonempty V] (B C : Finset V) :
    density (fun x y => x ∈ C ∧ y ∉ B) = share C * (1-share B) := by
  have h1 (x y : V) : flag (x ∈ C ∧ y ∉ B) = flag (x ∈ C) * (1 - flag (y ∈ B)) := by
    by_cases hc : x ∈ C <;> by_cases hb : y ∈ B <;> simp [flag,hc,hb]
  have h2 (E : Finset V) : ∑ i, flag (i ∈ E) = (E.card:ℝ) := by
    simpa [hits] using hits_sum id E
  simp_rw [density,h1,Fintype.expect_eq_sum_div_card,← mul_sum,sum_sub_distrib,
    h2,← sum_div,← sum_mul,h2]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,share]
  have hn : (0:ℝ) < Fintype.card V := by positivity
  field_simp

lemma empty_density : density (fun _ _ : V => False) = 0 := by
  simp [density,flag]

variable {P : J → Finset I} {H : I → I → V → V → Prop} {B C : Finset V}

lemma outgoing [Nonempty V] (h : Outgoing H c ε) (hp : Regular P d R)
    (hd : d ≤ 2 * bits (Fintype.card V))
    (hc : d * (share C * (1-share B)) ≤ (2*c-ε) * bits (Fintype.card V)) :
    Outgoing (extend H P B C) c ε := by
  rintro (i|i)
  · have h1 := h i
    constructor
    · rw [Fintype.sum_sum_type]
      simpa only [extend,empty_density,sum_const_zero,add_zero] using h1.1
    · rw [← flags_card,Fintype.sum_sum_type]
      have := h1.2
      rw [← flags_card] at this
      have hz : ∑ j : J, flag (∃ x y, extend H P B C (.inl i) (.inr j) x y) = 0 := by
        simp [extend,flag]
      rw [hz,add_zero]
      exact this
  · constructor
    · have h1 (j : I) : density (extend H P B C (.inr i) (.inl j)) =
          if j ∈ P i then share C * (1-share B) else 0 := by
        by_cases hj : j ∈ P i
        · simpa [extend,hj] using rectangle B C
        · simp [extend,hj,empty_density]
      rw [Fintype.sum_sum_type]
      simp_rw [h1]
      rw [← sum_filter]
      simpa [extend,empty_density,hp.1] using hc
    · rw [← flags_card,Fintype.sum_sum_type]
      apply le_trans _ hd
      have h₂ : ∑ j : J, flag (∃ x y, extend H P B C (.inr i) (.inr j) x y) = 0 := by
        simp [flag,extend]
      rw [h₂,add_zero,← hp.1 i]
      apply flags_card_le
      rintro j ⟨x,y,hj⟩
      exact hj.1

end Layer
end Ramsey.Transversal
