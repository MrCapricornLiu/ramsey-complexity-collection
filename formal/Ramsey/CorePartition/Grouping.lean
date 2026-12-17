module
public import Ramsey.CorePartition.SelectionGoal

/-! # Splitting a colour class with a common auxiliary index -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

theorem grouping : GroupingGoal := by
  intro I C _ _ t n hn
  let k := Fintype.card I
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  have h : Fintype.card I ≤ Fintype.card (Fin n × Fin (k/n+1)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.lt_mul_div_succ k hn).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let g (i : I) := (t i, (e i).1)
  refine ⟨g,fun i => rfl,?_⟩
  intro i
  let S := univ.filter (fun j => g i = g j)
  have he : Function.Injective (fun j : S => (e j.1).2) := by
    intro x y hxy
    have hx := congrArg Prod.snd (mem_filter.mp x.2).2
    have hy := congrArg Prod.snd (mem_filter.mp y.2).2
    exact Subtype.ext (e.injective (Prod.ext (hx.symm.trans hy) hxy))
  have hS : S.card ≤ k/n+1 := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ he
  have h' : (S.card:ℝ) ≤ (k:ℝ)/(n:ℝ) + 1 := calc
    _ ≤ (↑(k/n+1 : ℕ) : ℝ) := by exact_mod_cast hS
    _ ≤ _ := by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add Nat.cast_div_le le_rfl
  have hcard : (𝔼 j, flag (g i = g j)) = (S.card:ℝ)/(k:ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    have hflag (j : I) : flag (g i = g j) = (if g i = g j then 1 else 0) := by
      by_cases h : g i = g j <;> simp [h,flag]
    simp only [hflag,sum_boole]
    rfl
  rw [hcard]
  refine (div_le_div_of_nonneg_right h' hk.le).trans_eq ?_
  change ((k:ℝ)/n + 1) / k = 1/(n:ℝ) + 1/(k:ℝ)
  field_simp

end Ramsey.CorePartition
