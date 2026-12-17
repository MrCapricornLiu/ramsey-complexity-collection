module
public import Ramsey.ReserveJanson.StabilityGoal
public import Ramsey.ReserveJanson.Rates

/-! # Global densities count the original indexed clauses -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} [Fintype V] {k : ℕ}

theorem filter_count {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) = ∑ x, flag (P x) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [flag,h]

theorem columns_count (R : Forbidden k V) : ((columns R).card : ℝ) = volume R := by
  unfold columns volume
  rw [filter_count, Fintype.sum_prod_type]

def inside (R : Forbidden k V) (U : Finset (Fin k)) : Forbidden k V :=
  fun i j u v => i ∈ U ∧ j ∈ U ∧ R i j u v

theorem restrict_rate (R : Forbidden k V) (U : Finset (Fin k)) :
    CoreCost.mass (globalRates (inside R U)) univ = CoreCost.mass (globalRates R) U := by
  have h (i j) : globalRates (inside R U) i j =
      if i ∈ U then (if j ∈ U then globalRates R i j else 0) else 0 := by
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
      simp [globalRates, chosen, inside, hi, hj, show flag False = 0 by simp [flag]]
  unfold CoreCost.mass
  simp only [h, sum_ite_irrel, sum_const_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem all_rate (R : Forbidden k V) :
    CoreCost.mass (globalRates R) univ =
      volume R / ((Fintype.card V : ℝ) * (Fintype.card V - 1)) :=
  (rates R (fun _ x => (Fin.elim0 x : V))).2.2.2

theorem mem_columns {R : Forbidden k V} {t : Column k V} :
    t ∈ columns R ↔ t.2.1 ≠ t.2.2 ∧ R t.1.1.1 t.1.1.2 t.2.1 t.2.2 := by
  simp only [columns, mem_filter, mem_univ, true_and]

theorem mem_complete {E : V → V → Bool} {c : Bool} {U : Finset (Fin k)} {t : Column k V} :
    t ∈ complete E c U ↔ t.1.1.1 ∈ U ∧ t.1.1.2 ∈ U ∧ t.2.1 ≠ t.2.2 ∧ E t.2.1 t.2.2 ≠ c := by
  simp only [complete, mem_filter, mem_univ, true_and]

theorem inside_count [DecidableEq V] {R : Forbidden k V} {E : V → V → Bool} {c : Bool}
    (ho : Opposite E c R) (hn : 1 < (Fintype.card V : ℝ)) (U : Finset (Fin k)) :
    ((columns R ∩ complete E c U).card : ℝ) = CoreCost.mass (globalRates R) U *
      ((Fintype.card V : ℝ) * (Fintype.card V - 1)) := by
  have h : columns R ∩ complete E c U = columns (inside R U) := by
    ext t
    simp only [mem_inter, mem_columns, mem_complete, inside]
    constructor
    · rintro ⟨⟨hne,hr⟩,hi,hj,_⟩
      exact ⟨hne,hi,hj,hr⟩
    · rintro ⟨hne,hi,hj,hr⟩
      exact ⟨⟨hne,hr⟩,hi,hj,hne,ho _ _ t.1.property _ _ hne hr⟩
  rw [h, columns_count, ← restrict_rate, all_rate, div_mul_cancel₀ _ (by positivity)]

def innerPairs (U : Finset (Fin k)) : Finset (PricePair k) :=
  univ.filter fun p => p.val.1 ∈ U ∧ p.val.2 ∈ U

theorem inner_count (U : Finset (Fin k)) : (innerPairs U).card ≤ U.card.choose 2 := by
  let f : ↥(innerPairs U) → UpperPairs ↥U := fun p =>
    ⟨(⟨p.val.val.1, (mem_filter.mp p.property).2.1⟩,
      ⟨p.val.val.2, (mem_filter.mp p.property).2.2⟩), p.val.property⟩
  have hf : Injective f := by
    intro a b h
    exact Subtype.ext (Subtype.ext (Prod.ext
      (congrArg (fun p : UpperPairs ↥U => p.1.1.val) h)
      (congrArg (fun p : UpperPairs ↥U => p.1.2.val) h)))
  have h := Fintype.card_le_of_injective f hf
  unfold UpperPairs at h
  rwa [Fintype.card_coe, Fintype.card_subtype, Fintype.card_product_filter_lt,
    Fintype.card_coe] at h

theorem complete_count {E : V → V → Bool} {a : ℝ} (h : Balanced a E)
    (c : Bool) (U : Finset (Fin k)) :
    ((complete E c U).card : ℝ) ≤
      (U.card.choose 2 : ℝ) * ((1/2+a) * (Fintype.card V : ℝ)^2) := by
  let X := univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ E p.1 p.2 ≠ c)
  have hc : complete E c U = innerPairs U ×ˢ X := by
    ext t
    simp [complete,innerPairs,X,and_assoc]
  rw [hc,card_product,Nat.cast_mul]
  have hx : (X.card : ℝ) ≤ (1/2+a) * (Fintype.card V : ℝ)^2 := by
    unfold X
    rw [filter_count]
    exact h c
  exact mul_le_mul (by exact_mod_cast inner_count U) hx (by positivity) (by positivity)

theorem complete_disjoint (E : V → V → Bool) (S T : Finset (Fin k)) :
    Disjoint (complete E false S) (complete E true T) := by
  apply disjoint_left.mpr
  intro t hs ht
  have h₁ := (mem_filter.mp hs).2.2.2.2
  have h₂ := (mem_filter.mp ht).2.2.2.2
  cases he : E t.2.1 t.2.2
  · exact h₁ he
  · exact h₂ he

end Ramsey.ReserveJanson
