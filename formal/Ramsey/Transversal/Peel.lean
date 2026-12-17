module
public import Ramsey.Transversal.TotalGoal

/-! # Peeling a symmetric cost table

Maximize the number of deletions subject to the residual square budget.
A row above the allowed threshold would permit one more deletion. Thus
every row is bounded on the final set, and nonnegativity gives the same
bound on each of its subsets.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace PeelProof

variable {I : Type} {w : I → I → ℝ} {S : Finset I} {i : I}

/-- Deleting a position removes its row and column. Their intersection has weight zero. -/
private theorem remove (hd : ∀ i, w i i = 0) (hs : ∀ i j, w i j = w j i)
    (hi : i ∈ S) :
    expense w S = expense w (S.erase i) + 2 * ∑ j ∈ S, w i j := by
  have hrow (j : I) : (∑ k ∈ S, w j k) = (∑ k ∈ S.erase i, w j k) + w i j := by
    rw [hs i j]
    exact (sum_erase_add S (w j) hi).symm
  have hz : (∑ j ∈ S.erase i, w i j) = ∑ j ∈ S, w i j := by
    simpa only [hd, add_zero] using sum_erase_add S (w i) hi
  calc
    _ = (∑ j ∈ S.erase i, ∑ k ∈ S, w j k) + ∑ j ∈ S, w i j :=
      (sum_erase_add S (fun j => ∑ k ∈ S, w j k) hi).symm
    _ = (∑ j ∈ S.erase i, ((∑ k ∈ S.erase i, w j k) + w i j)) + ∑ j ∈ S, w i j := by
      rw [sum_congr (s₁ := S.erase i) rfl (fun j _ => hrow j)]
    _ = _ := by rw [sum_add_distrib, hz, two_mul, add_assoc]; rfl

variable [Fintype I]

private theorem erased_step (hi : i ∈ S) : erased (S.erase i) = erased S + 1 := by
  unfold erased
  rw [card_erase_of_mem hi]
  have hpos : 0 < S.card := card_pos.mpr ⟨i, hi⟩
  have hsize := card_le_univ S
  omega

/-- At residual scale r, the deletion saves at least `4*c*r`.
The square budget decreases by `4*c*r - 2*c`. -/
private theorem preserve {c : ℝ} {M : ℕ} (hc : 0 ≤ c)
    (hd : ∀ i, w i i = 0) (hs : ∀ i j, w i j = w j i)
    (hb : expense w S ≤ 2*c*(M - (erased S : ℝ))^2) (hi : i ∈ S)
    (hr : 2*c*(M - (erased S : ℝ)) ≤ ∑ j ∈ S, w i j) :
    expense w (S.erase i) ≤ 2*c*(M - (erased (S.erase i) : ℝ))^2 := by
  rw [remove hd hs hi] at hb
  rw [erased_step hi, Nat.cast_add, Nat.cast_one]
  linarith only [hc, hb, hr]

end PeelProof

open PeelProof in
theorem peel : PeelGoal := by
  intro I _ c M w hc hd hs hn htotal
  let A : Finset (Finset I) :=
    {S | erased S ≤ M ∧ expense w S ≤ 2*c*(M - (erased S : ℝ))^2}
  have hall : (univ : Finset I) ∈ A := by simp [A, erased, htotal]
  obtain ⟨S, hS, hmax⟩ := A.exists_max_image erased ⟨univ, hall⟩
  obtain ⟨hsize, hb⟩ := (mem_filter.mp hS).2
  have row (i : I) (hi : i ∈ S) :
      (∑ j ∈ S, w i j) ≤ 2*c*(M - (erased S : ℝ)) := by
    rcases lt_or_eq_of_le hsize with hlt | heq
    · apply le_of_not_gt
      intro h
      have hsize' : erased (S.erase i) ≤ M := by rw [erased_step hi]; exact hlt
      have hmem : S.erase i ∈ A := mem_filter.mpr
        ⟨mem_univ _, hsize', preserve hc hd hs hb hi h.le⟩
      have hle := hmax _ hmem
      rw [erased_step hi] at hle
      exact Nat.not_succ_le_self _ hle
    · have hrow : (∑ j ∈ S, w i j) ≤ expense w S :=
        single_le_sum (fun k _ => sum_nonneg fun j _ => hn k j) hi
      exact hrow.trans (hb.trans (by simp [heq]))
  refine ⟨S, hsize, ?_⟩
  intro T hT
  calc
    _ ≤ ∑ _i ∈ T, 2*c*(M - (erased S : ℝ)) := by
      refine sum_le_sum fun i hi => le_trans ?_ (row i (hT hi))
      exact sum_le_sum_of_subset_of_nonneg hT (fun j _ _ => hn i j)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end Ramsey.Transversal
