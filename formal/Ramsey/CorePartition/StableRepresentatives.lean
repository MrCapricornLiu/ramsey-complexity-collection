module
public import Ramsey.CorePartition.RowBudget
public import Ramsey.CorePartition.Representatives

/-! # Simultaneous selection for arbitrary target loads -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

theorem stable_representatives : StableRepresentativesGoal := by
  intro I V C _ _ _ _ p A c η δ s hp ha hr _ hd hs hsmall d
  let k := (Fintype.card I : ℝ)
  let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
  let f (r : I → V) := rowBudget p A d r (typed c r J)
  let q (r : I → V) := mixedC4 (selected p c r) (residual A c J)
  let h (r : I → V) := tiny p c s r
  have hJ : Block J := block_model hp ha c
  have hk : 0 < k^2 := by unfold k; positivity
  have he : independent p (fun r => f r + k^2*(q r + h r)) ≤ δ*k^2 := by
    rw [independent_add,independent_mul,independent_add]
    have he₁ : independent p f ≤ k * (3 * Real.sqrt k + 1) + 2 * η * k^2 :=
      mean_budget hp ha hr d
    have he₂ : independent p q + independent p h ≤ 4*η + 12/k + k*Fintype.card C*s :=
      add_le_add (selected_four hp ha hr) (tiny_mean hp c hs)
    refine (add_le_add he₁ (mul_le_mul_of_nonneg_left he₂ hk.le)).trans ?_
    refine le_trans (le_of_eq ?_) hsmall
    unfold rowLoss k
    ring
  obtain ⟨r,hz⟩ := pick hp he
  have hf : 0 ≤ f r := rowBudget_nonneg _ _ _ _ _
  have hq : 0 ≤ q r := mixedC4_nonneg (selected_law hp c r) (residual_symm ha hJ c)
  have hh : 0 ≤ h r := sum_nonneg fun _ _ => flag_nn _
  have hsum : q r + h r ≤ δ := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hf,hz]
  have ht : h r < 1 := by linarith only [hsum,hq,hd]
  have hcost : f r ≤ δ*k^2 := by
    linarith only [hz,mul_nonneg hk.le (add_nonneg hq hh)]
  exact ⟨r,tiny_ok ht,stable_of_rows hcost, by change q r ≤ δ; linarith only [hsum,hh]⟩

end Ramsey.CorePartition
