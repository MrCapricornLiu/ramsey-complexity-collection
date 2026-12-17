module
public import Ramsey.CoreCost.Projection

/-! # The cost of a small prescribed set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type}

theorem internal {B : I → I → ℝ} (h : Kernel B) (hh : ∀ i j, B i j ≤ 1) (S : Finset I) :
    mass B S ≤ (S.card:ℝ)*(S.card-1)/2 := by
  unfold mass
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have ht := sum_le_sum (s:=S.erase i) (fun j _ => hh i j)
  rw [sum_erase_eq_sub hi,h.diag,sub_zero,sum_const,nsmul_eq_mul,mul_one,
    card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one] at ht
  exact ht

theorem small : SmallGoal := by
  intro I V _ _ q W B w Z m C hd hc S a π hπ h1 hn
  have hx (x : I → V) (h : x ∈ fibre w S a) := hn x (in_fibre.mp h).2
  have he := volume hd hc (Subset.rfl : fibre w S a ⊆ _)
    hπ (fun x h i hi => (hx x h i hi).1) 0 ((S.card:ℝ)*(S.card-1)/2)
  rw [← proj_on,Real.rpow_zero,mul_one] at he
  apply he
  intro x h
  have hw := (in_fibre.mp h).2
  have ez : excess (sample B x) m S Sᶜ π = 0 := by
    exact sum_eq_zero (fun i hi => max_eq_right (sub_nonpos.mpr (hx x h i hi).2))
  rw [ez,add_zero,add_zero]
  exact internal (hd.ok x hw).1 (h1 _ hw) S

end Ramsey.CoreCost
