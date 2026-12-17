module
public import Ramsey.Capacity.Root

/-! # Choosing the integer recursion depth -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

namespace Plan
variable {d R s : ℕ}

theorem scale (h : Fits d R) : leaf d R * 4^R = 2^d := by
  have := h.depth
  unfold leaf
  rw [show 4 = 2^2 by decide,← pow_mul,Nat.pow_sub_mul_pow _ (by omega)]

theorem next_mass (h : Fits d R) (hn : ¬ Fits d (R+1)) :
    leaf d R * (d+1) ≤ 2^20 * 2^d := by
  have hd : d+1 ≤ 2^20 * 4^R := by
    unfold Fits at hn
    rw [pow_succ] at hn
    omega
  calc
    _ ≤ leaf d R * (2^20 * 4^R) := Nat.mul_le_mul_left _ hd
    _ = 2^20 * (leaf d R * 4^R) := by ring
    _ = _ := by rw [scale h]

theorem next_saving (h : Fits d R) (hn : 2^d < s*2^(R+1)) :
    leaf d R ≤ 4*(s^2 / 2^d + 1) := by
  have hs : (2^d)^2 ≤ 4*s^2 * 4^R := by
    apply (Nat.pow_le_pow_left hn.le 2).trans
    rw [pow_succ 2 R,mul_pow,mul_pow,← pow_mul,mul_comm R 2,pow_mul]
    exact le_of_eq (by ring)
  have h₁ : leaf d R * 2^d ≤ 4*s^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^R by positivity)
    rw [mul_right_comm,scale h,← sq]
    exact hs
  have h₂ : s^2 ≤ 2^d * (s^2 / 2^d + 1) := (Nat.lt_mul_div_succ _ (by positivity)).le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^d by positivity)
  exact h₁.trans ((Nat.mul_le_mul_left 4 h₂).trans_eq (by ring))

theorem depth_choice (hd : 2^18 ≤ d) (hs : s ≤ 2^d) :
    ∃ R, Fits d R ∧ s ≤ 2^(d-R) ∧
      leaf d R*(d+1) ≤ 2^20*2^d + 4*(s^2/2^d+1)*(d+1) := by
  let P (R : ℕ) := Fits d R ∧ s*2^R ≤ 2^d
  let R := Nat.findGreatest P d
  have h : P R := Nat.findGreatest_spec (P:=P) (Nat.zero_le d) ⟨by simpa only [Fits,pow_zero,mul_one] using hd,by simpa only [pow_zero,mul_one] using hs⟩
  have hh := h.1.depth
  have hn : ¬ P (R+1) := Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self R) (by omega)
  have hr : s ≤ 2^(d-R) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^R by positivity)
    rw [Nat.pow_sub_mul_pow _ (by omega)]
    exact h.2
  refine ⟨R,h.1,hr,?_⟩
  by_cases hnext : Fits d (R+1)
  · have g : 2^d < s*2^(R+1) := lt_of_not_ge (fun e => hn ⟨hnext,e⟩)
    exact (Nat.mul_le_mul_right (d+1) (next_saving h.1 g)).trans (Nat.le_add_left _ _)
  exact (next_mass h.1 hnext).trans (Nat.le_add_right _ _)

end Plan

end Ramsey.Capacity
