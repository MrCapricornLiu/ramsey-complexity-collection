module
public import Ramsey.CoreLocal.Goal

/-! # Internal pair weights and stars removed at a sampling step -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} {W : Table I V} {T S : Finset I}

def star (W : Table I V) (T : Finset I) (i : I) (z : I → V) (y : V) : ℝ :=
  ∏ j ∈ T, W j i (z j) y

theorem star_nonneg (hW : CoreFlow.Matrix W) (T : Finset I) (i : I) (z : I → V) (y : V) :
    0 ≤ star W T i z y := prod_nonneg fun _ _ => hW.lo _ _ _ _

theorem star_le (hW : CoreFlow.Matrix W) (ht : T.card ≤ 4) (i : I) (z : I → V) (y : V) :
    star W T i z y ≤ 16 := by
  calc
    _ ≤ ∏ _j ∈ T, (2:ℝ) := prod_le_prod₀ (fun _ _ => hW.lo _ _ _ _) fun _ _ => hW.hi _ _ _ _
    _ ≤ (2:ℝ)^4 := by rw [prod_const]; exact pow_le_pow_right₀ (by norm_num) ht
    _ = _ := by norm_num

theorem star_fixed {i j : I} (h : j ∉ T) (z : I → V) (x y : V) :
    star W T i (Function.update z j x) y = star W T i z y := by
  refine prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hl h)]

variable [Fintype I]

theorem mem_edges {i j : I} : (i,j) ∈ edges T ↔
    i ∈ T ∧ j ∈ T ∧ Fintype.equivFin I i < Fintype.equivFin I j := by
  simp [edges, and_assoc]

theorem card_edges (T : Finset I) : (edges T).card = T.card.choose 2 := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  exact card_product_filter_lt

theorem edges_small (ht : T.card ≤ 4) : (edges T).card ≤ 6 := by
  rw [card_edges]
  exact (Nat.choose_le_choose 2 ht).trans (by decide)

theorem pairs_nonneg (hW : CoreFlow.Matrix W) (T : Finset I) (z : I → V) :
    0 ≤ pairs W T z := prod_nonneg fun _ _ => hW.lo _ _ _ _

theorem pairs_le (hW : CoreFlow.Matrix W) (ht : T.card ≤ 4) (z : I → V) :
    pairs W T z ≤ 64 := by
  calc
    _ ≤ ∏ _e ∈ edges T, (2:ℝ) :=
      prod_le_prod₀ (fun _ _ => hW.lo _ _ _ _) fun _ _ => hW.hi _ _ _ _
    _ ≤ (2:ℝ)^6 := by rw [prod_const]; exact pow_le_pow_right₀ (by norm_num) (edges_small ht)
    _ = _ := by norm_num

theorem pairs_on (W : Table I V) (T : Finset I) : On T (pairs W T) := by
  intro z z' hz
  refine prod_congr rfl fun e he => ?_
  obtain ⟨hi, hj, _⟩ := mem_edges.mp he
  rw [hz _ hi, hz _ hj]

theorem pairs_fixed {i : I} (h : i ∉ T) (z : I → V) (y : V) :
    pairs W T (Function.update z i y) = pairs W T z :=
  pairs_on W T _ _ (fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj h) _ _)

theorem pairs_empty (W : Table I V) (z : I → V) : pairs W ∅ z = 1 := by
  simp [pairs, edges]

theorem pairs_insert {i : I} (hs : ∀ j l a b, W j l a b = W l j b a)
    (hi : i ∉ T) (z : I → V) :
    pairs W (insert i T) z = pairs W T z * star W T i z (z i) := by
  let e := Fintype.equivFin I
  let m := fun j l => if e j < e l then W j l (z j) (z l) else 1
  have decomp (U : Finset I) : pairs W U z = ∏ j ∈ U, ∏ l ∈ U, m j l := by
    rw [pairs, edges, prod_filter, prod_product]
  have diagonal : m i i = 1 := by simp [m]
  have hm (j) (hj : j ∈ T) : m i j * m j i = W j i (z j) (z i) := by
    have hne : e j ≠ e i := e.injective.ne (ne_of_mem_of_not_mem hj hi)
    rcases hne.lt_or_gt with h | h
    · simp [m, h, h.not_gt]
    · simp [m, h, h.not_gt, hs i j]
  rw [decomp, decomp, prod_insert hi]
  simp_rw [prod_insert hi]
  rw [diagonal, one_mul, prod_mul_distrib]
  unfold star
  rw [← prod_congr (s₁ := T) rfl hm, prod_mul_distrib]
  ring

end Ramsey.CoreLocal
