module
public import Ramsey.Scale.Upper

/-! # An exact color class still admits exponential slack for the union bound -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

open Ramsey.Scale
open Ramsey.Simultaneous (cost prefactor size)
variable {b k : ℕ}


def bill (b k : ℕ) :=
  (2:ℝ)^k*k*2^k * loss b (2*(b/8)) (2^(b-b/32-1)) (2^(b/4)) (4*((2^b)^k)^2)
    ((2^b)^k) (b/8)

theorem room (hb : 512 ≤ b) (hk : k ≤ b^2) :
    cost b k + b*k*2^(b/4) ≤ 2^(b/2) := by
  calc
    _ ≤ 2^(b/8)*2^(b/4)+2^(b/8)*2^(b/4) :=
      Nat.add_le_add ((size hb hk).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (b/4))))
        (Nat.mul_le_mul_right _ (cubic hb hk))
    _ = 2^(b/8+b/4+1) := by rw [← mul_two,← pow_add,← pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem decay (hb : 512 ≤ b) :
    (1-gain b (2*(b/8)))^(2^(b-b/32-1):ℕ) ≤ Real.exp (-(2:ℝ)^(b/2+1)) := by
  have hn := sub_nonneg.mpr (gain_range b (2*(b/8))).2
  refine (pow_le_pow_left₀ hn (Real.one_sub_le_exp_neg _) _).trans ?_
  rw [← Real.exp_nat_mul,mul_neg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  unfold gain
  push_cast
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  have hh : 4*((b:ℝ)+1) ≤ 2^(b/8) := by
    exact_mod_cast (show 4*(b+1) ≤ 2^(b/8) by have := padding hb; omega)
  calc
    _ ≤ (2:ℝ)^(b/2+1)*(2^(b/8)*2^(2*(b/8))) := by gcongr
    _ ≤ (2:ℝ)^(b-b/32-1) := by
      rw [← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem coefficient (hb : 512 ≤ b) (k : ℕ) :
    (2:ℝ)^k * k * 2^k * (4 * 4^(2*(b/8)) * ((1+4*((2^b)^k)^2)*(2^b)^k))^(b/8) ≤
      Real.exp (cost b k) := by
  have h := prefactor b k
  push_cast at h
  have ht : (4:ℝ)*4^(2*(b/8)) ≤ 2*2^(b-b/32-1)*3^(b/8) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_trans _ h
  gcongr

theorem numeric (hb : 512 ≤ b) (hk : k ≤ b^2) :
    bill b k ≤ Real.exp (-(2:ℝ)^(b/2)) := by
  have hprice : (cost b k:ℝ) + ↑(b*k*2^(b/4):ℕ) ≤ 2^(b/2) := by
    exact_mod_cast room hb hk
  have hpower : (((2:ℝ)^b)^k)^(2^(b/4):ℕ) ≤ Real.exp (↑(b*k*2^(b/4):ℕ)) := by
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num) h (b*k*2^(b/4))
  have h₁ := mul_le_mul (coefficient hb k) hpower (by positivity) (Real.exp_pos _).le
  have hn := sub_nonneg.mpr (gain_range b (2*(b/8))).2
  refine le_trans (le_of_eq ?_) ((mul_le_mul h₁ (decay hb) (pow_nonneg hn _)
    (by positivity)).trans ?_)
  · unfold bill loss
    push_cast
    ring
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rw [pow_succ]
  linarith

end Ramsey.Implant
