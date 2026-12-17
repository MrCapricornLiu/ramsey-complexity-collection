module
public import Ramsey.Capacity.Goal

/-! # Integral matching quotas and tolerances along the recursion -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

namespace Plan

variable {d R j : ℕ}

/-- Required pairs at a node on level j of a depth R recursion. -/
def quota (d R j : ℕ) := 3*2^(d-2*j) + 2^(d-3*j) - 2^(d-j-R)

/-- Guaranteed savings at that node. -/
def saving (d R j : ℕ) := 2^(d-j-R)

/-- The size of a terminal matching and the lightness requirement. -/
def leaf (d R : ℕ) := 2^(d-2*R)
def limit (d R : ℕ) := 2^(d-2*R-10)
def weight (d R j : ℕ) := 2^(d-4*j-10) + limit d R
def turns (j : ℕ) := 4*j + 16

theorem quota_hi : quota d R j ≤ 4*2^(d-2*j) := by
  have h : 2^(d-3*j) ≤ 2^(d-2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.sub_le _ _).trans (show 3*2^(d-2*j)+2^(d-3*j) ≤ 4*2^(d-2*j) by omega)

theorem quota_lo (hj : j ≤ R) : 2*2^(d-2*j) ≤ quota d R j := by
  have h : 2^(d-j-R) ≤ 2^(d-2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_sub_of_add_le
  exact le_trans (show 2*2^(d-2*j) + 2^(d-j-R) ≤ 3*2^(d-2*j) by omega)
    (Nat.le_add_right _ _)

theorem quota_pos (hj : j ≤ R) : 0 < quota d R j := by
  exact lt_of_lt_of_le (by positivity) (quota_lo hj)

theorem savings (hj : j ≤ R) : saving d R j ≤ quota d R j := by
  have h : 2^(d-j-R) ≤ 2^(d-2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have := quota_lo (d:=d) hj
  unfold saving
  omega

theorem terminal : saving d R R = leaf d R := by
  unfold saving leaf
  congr 1
  omega

theorem fork (hd : 4*R+10 ≤ d) (hj : j < R) :
    2*saving d R (j+1) = saving d R j := by
  unfold saving
  rw [← pow_succ']
  congr 1
  omega

theorem lightness (hd : 4*R+10 ≤ d) (hj : j ≤ R) :
    45*weight d R j ≤ quota d R j := by
  have h₁ : 1024*2^(d-4*j-10) ≤ 2^(d-2*j) := by
    rw [show 1024 = 2^10 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 1024*limit d R ≤ 2^(d-2*j) := by
    unfold limit
    rw [show 1024 = 2^10 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := quota_lo (d:=d) hj
  unfold weight
  omega

theorem mass (hd : 4*R+10 ≤ d) (hj : j ≤ R) :
    49*2^d ≤ 2^(turns j) * weight d R j := by
  have h : 2^(turns j) * 2^(d-4*j-10) = 64*2^d := by
    unfold turns
    rw [show 64 = 2^6 by decide, ← pow_add,← pow_add]
    congr 1
    omega
  unfold weight
  rw [mul_add,h]
  omega

/-- The two error reserves are largest near opposite ends of the tree. -/
theorem gap (hd : 4*R+10 ≤ d) (hj : j < R) :
    quota d R j = 4*quota d R (j+1) + (2^(d-3*j-1)+2^(d-j-R)) := by
  have h₂ : 4*2^(d-2*(j+1)) = 2^(d-2*j) := by
    rw [show 4 = 2^2 by decide,← pow_add]
    congr 1
    omega
  have h₃ : 2*2^(d-3*j-1) = 2^(d-3*j) := by
    rw [← pow_succ']
    congr 1
    omega
  have h₄ : 4*2^(d-3*(j+1)) = 2^(d-3*j-1) := by
    rw [show 4 = 2^2 by decide,← pow_add]
    congr 1
    omega
  have h₅ := fork hd hj
  unfold saving at h₅
  have h₆ : 2^(d-j-R) ≤ 2^(d-2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold quota
  omega


theorem quota_step (hd : 4*R+10 ≤ d) (hj : j < R) :
    4*quota d R (j+1) ≤ quota d R j := by
  rw [gap hd hj]
  exact Nat.le_add_right _ _

theorem error_budget (hd : 4*R+10 ≤ d) (hj : j < R) :
    45*quota d R j*weight d R j ≤ (quota d R j - 4*quota d R (j+1))^2 := by
  have h₁ : 256*(2^(d-2*j)*2^(d-4*j-10)) = (2^(d-3*j-1))^2 := by
    rw [show 256 = 2^8 by decide,← pow_add,← pow_add,← pow_mul]
    congr 1
    omega
  have h₂ : 1024*(2^(d-2*j)*limit d R) = (2^(d-j-R))^2 := by
    unfold limit
    rw [show 1024 = 2^10 by decide,← pow_add,← pow_add,← pow_mul]
    congr 1
    omega
  have h₃ : quota d R j - 4*quota d R (j+1) = 2^(d-3*j-1)+2^(d-j-R) := by
    rw [gap hd hj,Nat.add_sub_cancel_left]
  calc
    _ ≤ 45*(4*2^(d-2*j))*weight d R j := by gcongr; exact quota_hi
    _ = 180*(2^(d-2*j)*2^(d-4*j-10)) + 180*(2^(d-2*j)*limit d R) := by
      unfold weight
      ring
    _ ≤ (2^(d-3*j-1))^2 + (2^(d-j-R))^2 := by rw [← h₁,← h₂]; gcongr <;> decide
    _ ≤ _ := by
      rw [h₃,add_sq]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _

end Plan

end Ramsey.Capacity
