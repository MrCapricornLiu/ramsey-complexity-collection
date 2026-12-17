module
public import Ramsey.CellDag.Cover

/-! # Counting repeated independent trials with integer arithmetic -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellCover
open CellDag

variable {x y n B Q K L t : ℕ}

/-- The constant and linear contributions in the binomial expansion. -/
theorem linear_term (x y n : ℕ) : (x+n*y)*x^n ≤ x*(x+y)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (x+(n+1)*y)*x ≤ (x+n*y)*(x+y) := by
      linarith only [Nat.zero_le (n*y*y)]
    calc
      _ = ((x+(n+1)*y)*x)*x^n := by rw [pow_succ']; ring
      _ ≤ ((x+n*y)*(x+y))*x^n := Nat.mul_le_mul_right _ h
      _ = ((x+n*y)*x^n)*(x+y) := by ring
      _ ≤ (x*(x+y)^n)*(x+y) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

/-- Among K-tuples from Q choices of which B are good, fewer than
half miss every good choice once K B is at least Q. -/
theorem miss_half (hq : 0 < Q) (hb : B ≤ Q) (hk : Q ≤ K*B) :
    2*(Q-B)^K < Q^K := by
  have hp : 0 < K*B := hq.trans_le hk
  have hk' : 0 < K := Nat.pos_of_mul_pos_right hp
  have hb' : 0 < B := Nat.pos_of_mul_pos_left hp
  by_cases he : Q-B = 0
  · rw [he,zero_pow hk'.ne',mul_zero]
    exact pow_pos hq _
  have ht : 2*(Q-B) < Q-B+K*B := by omega
  have hm := linear_term (Q-B) B K
  rw [Nat.sub_add_cancel hb] at hm
  apply Nat.lt_of_mul_lt_mul_left (a:=Q-B)
  rw [← mul_assoc,mul_comm (Q-B) 2]
  exact (Nat.mul_lt_mul_of_pos_right ht (pow_pos (Nat.pos_of_ne_zero he) K)).trans_le hm

/-- Repeat the preceding experiment L times, independently. This
suffices for a union over at most 2^t events whenever t ≤ L. -/
theorem miss (hq : 0 < Q) (hb : B ≤ Q) (hk : Q ≤ K*B) (ht : t ≤ L) (hl : 0 < L) :
    2^t * (Q-B)^(K*L) < Q^(K*L) := by
  rw [pow_mul,pow_mul]
  have hu := Nat.pow_lt_pow_left (miss_half hq hb hk) hl.ne'
  rw [mul_pow] at hu
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)) hu

end Ramsey.CellCover
