module
public import Ramsey.CellDag.Bands

/-! # Binomial tails and the middle layer -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBands
open CellTree CellDag

variable {n d e : ℕ}

def peak (n : ℕ) := n.choose (n/2)

theorem volume_succ (n d : ℕ) : volume n (d+1) = volume n d + n.choose (d+1) :=
  sum_range_succ _ _

theorem volume_mono (n : ℕ) (h : d ≤ e) : volume n d ≤ volume n e :=
  sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))

/-- Missing mass at the upper end as a reflected lower tail. -/
theorem complement (hd : d ≤ n) :
    volume n d + ∑ j ∈ range (n-d), n.choose j = 2^n := by
  have he : ∑ j ∈ range (n-d), n.choose (d+1+j) =
      ∑ j ∈ range (n-d), n.choose j := by
    conv => rhs; rw [← Finset.sum_range_reflect]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [show n-d-1-j = n-(d+1+j) by omega,Nat.choose_symm (by omega)]
  rw [← Nat.sum_range_choose,show n+1 = (d+1)+(n-d) by omega,sum_range_add,he]
  rfl

theorem lower_half (n : ℕ) : 2^n ≤ 2*volume n (n/2) := by
  have h : ∑ j ∈ range (n-n/2), n.choose j ≤ volume n (n/2) :=
    sum_le_sum_of_subset (range_mono (by omega))
  have := complement (Nat.div_le_self n 2)
  omega

theorem upper_half (n : ℕ) : 2*volume n (n/2) ≤ 2^n + peak n := by
  have h : ∑ j ∈ range (n/2), n.choose j ≤ ∑ j ∈ range (n-n/2), n.choose j :=
    sum_le_sum_of_subset (range_mono (by omega))
  have he := complement (Nat.div_le_self n 2)
  unfold volume peak at *
  rw [sum_range_succ] at he ⊢
  omega

theorem interval (n d e : ℕ) :
    volume n e ≤ volume n d + (e-d)*peak n := by
  rcases le_total e d with h|h
  · exact (volume_mono n h).trans (Nat.le_add_right _ _)
  have hh := sum_le_card_nsmul (range (e-d)) (fun j => n.choose (d+1+j))
    (peak n) (fun _ _ => Nat.choose_le_middle _ _)
  unfold volume
  rw [show e+1=d+1+(e-d) by omega,sum_range_add]
  simpa only [card_range,smul_eq_mul] using Nat.add_le_add_left hh (∑ j ∈ range (d+1), n.choose j)

/-- At distance at most n/101 from one end each omitted coefficient
is at most one hundredth of the next coefficient towards the centre. -/
theorem endpoint (hd : d ≤ n) (h : 101*(n-d) ≤ n) :
    99*2^n ≤ 100*volume n d := by
  have hu : 100 * ∑ j ∈ range (n-d), n.choose j ≤ 2^n := by
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ range (n-d), n.choose (j+1) := by
        refine sum_le_sum fun j hj => ?_
        have := mem_range.mp hj
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
        rw [Nat.choose_succ_right_eq,show 100*n.choose j*(j+1) = n.choose j*(100*(j+1)) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ ∑ j ∈ range n, n.choose (j+1) := sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))
      _ ≤ 2^n := by rw [← Nat.sum_range_choose,sum_range_succ']; exact Nat.le_add_right _ _
  have := complement hd
  omega

end Ramsey.CellBands
