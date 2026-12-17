module
public import Ramsey.CellTree.CellGoal

/-! # The lower half of the binomial distribution -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellRate
open CellTree

variable {n d h : ℕ}

theorem volume_pos (n d : ℕ) : 0 < volume n d := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩

theorem volume_add (n d h : ℕ) :
    volume n (d+h) = volume n d + ∑ j ∈ range h, n.choose (d+1+j) := by
  unfold volume
  rw [show d+h+1=d+1+h by omega,sum_range_add]

theorem volume_mono (n : ℕ) {d r : ℕ} (h : d ≤ r) : volume n d ≤ volume n r := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [volume_add]
  exact Nat.le_add_right _ _

theorem lower_half (n : ℕ) : 2^n ≤ 2 * volume n (n/2) := by
  let r := n/2
  have hr : n-r ≤ r+1 := by unfold r; omega
  have he : ∑ j ∈ range (n-r), n.choose (r+1+j) =
      ∑ j ∈ range (n-r), n.choose j := by
    conv => rhs; rw [← Finset.sum_range_reflect]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [show n-r-1-j = n-(r+1+j) by omega,Nat.choose_symm (by omega)]
  have hh : ∑ j ∈ range (n-r), n.choose j ≤ volume n r :=
    sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun _ _ _ => Nat.zero_le _)
  rw [← Nat.sum_range_choose,show n+1 = (r+1)+(n-r) by unfold r; omega,sum_range_add,he]
  change volume n r + _ ≤ 2 * volume n r
  omega

theorem pieces_le (n d : ℕ) : pieces n d ≤ 2^n :=
  (ceilDiv_le_iff_le_mul (volume_pos n d)).mpr (Nat.le_mul_of_pos_left _ (volume_pos n d))

theorem rounding (n d : ℕ) :
    pieces n d * volume n d ≤ 2^n + volume n d := by
  rw [pieces,Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

end Ramsey.CellRate
