module
public import Ramsey.Encoding.Defs

@[expose] public section

/-! # Counting one vertex permutation per position, as well as edge edits -/

noncomputable section
open scoped Classical
namespace Ramsey.Encoding
open Parity (editLimit)

variable {m b : ℕ}

abbrev EditCode (m b : ℕ) := Fin (editLimit m b) → Vert m × Vert m

private theorem factor (hb : 512 ≤ b) : 4*b^4 ≤ 2^b := by
  have h : 64 ≤ b := by omega
  clear hb
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ b h ih =>
    have hs : (8*(b+1))^4 ≤ (9*b)^4 := Nat.pow_le_pow_left (by omega) _
    simp only [mul_pow] at hs
    rw [pow_succ 2 b]
    omega

theorem capacity (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 3*m ≤ b^2) :
    (3*m)*((3*m)*(2*pool m b)) * (1+2^b) ≤ 2^(m-b) := by
  have hs : 4*(3*m)^2 ≤ 2^b := by
    refine (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk 2)).trans ?_
    rw [← pow_mul]
    exact factor hb
  have hu : 1+2^b ≤ 2*2^b := by have : 1 ≤ 2^b := Nat.one_le_two_pow; omega
  calc
    _ ≤ (3*m)*((3*m)*(2*pool m b)) * (2*2^b) := Nat.mul_le_mul_left _ hu
    _ = 4*(3*m)^2 * (pool m b * 2^b) := by ring
    _ ≤ 2^b * (pool m b * 2^b) := Nat.mul_le_mul_right _ hs
    _ = 2^(m-b) := by unfold pool; rw [← pow_add,← pow_add]; congr 1; omega

private def count (m b : ℕ) :=
  m * 2^m * (3*m) + (m+m) * editLimit m b + (3*m+3*m+b*(3*m)*2+1)

private theorem card :
    Fintype.card (Names m × EditCode m b) * (1 + exCount m b) ≤ 2^count m b := by
  have he : 1 + exCount m b ≤ 2^(3*m+3*m+b*(3*m)*2+1) := by
    have h : exCount m b = 2^(3*m+3*m+b*(3*m)*2) := by
      simp only [exCount,← pow_mul,← pow_add]
    rw [h,pow_succ]
    have : 1 ≤ 2^(3*m+3*m+b*(3*m)*2) := Nat.one_le_two_pow
    omega
  have hp : (2^m).factorial ≤ 2^(m*2^m) := by rw [pow_mul]; exact Nat.factorial_le_pow _
  rw [count,pow_add,pow_add 2 (_*_) (_*_)]
  refine Nat.mul_le_mul ?_ he
  simp only [Names,Positions,EditCode,Vert,Fintype.card_prod,Fintype.card_perm,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [pow_mul 2 (m*2^m),pow_mul 2 (m+m),pow_add 2 m m]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _)

private theorem surplus (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 3*m ≤ b^2) :
    count m b + m ≤ pool m b * pool m b := by
  have hlim : 2^m ≤ editLimit m b := Nat.pow_le_pow_right (by decide) (by omega)
  have hm' : m ≤ editLimit m b := Nat.lt_two_pow_self.le.trans hlim
  have hone : 1 ≤ editLimit m b := Nat.one_le_two_pow
  have hs : 3*m^2 + 2*m + (7+6*b) + 1 ≤ 2^(2*b) := by
    have hq : 3*m^2 ≤ b^4 := by
      have h := Nat.pow_le_pow_left hk 2
      rw [← pow_mul,show 2*2 = (4:ℕ) by decide] at h
      nlinarith only [h]
    have hq' : 2*m + (7+6*b) + 1 ≤ 2*b^4 := by
      have : b^2 ≤ b^4 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    exact le_trans (by omega) ((factor hb).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  calc
    _ = 3*m^2 * 2^m + 2*m * editLimit m b + (7+6*b)*m+1 := by unfold count; ring
    _ ≤ 3*m^2 * editLimit m b + 2*m * editLimit m b +
        (7+6*b) * editLimit m b + editLimit m b := by gcongr
    _ = (3*m^2 + 2*m + (7+6*b) + 1) * editLimit m b := by ring
    _ ≤ 2^(2*b) * editLimit m b := Nat.mul_le_mul_right _ hs
    _ = pool m b * pool m b := by
      unfold editLimit pool
      rw [← pow_add, ← pow_add]
      congr 1
      omega

theorem union_bound (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 3*m ≤ b^2) :
    (Fintype.card (Names m × EditCode m b) : ℝ) *
      ((1 + (exCount m b : ℝ)) * (1/2:ℝ)^(pool m b * pool m b)) ≤ (1/2:ℝ)^m := by
  have ht : (Fintype.card (Names m × EditCode m b) : ℝ) *
      (1 + (exCount m b : ℝ)) ≤ (2:ℝ)^count m b := by exact_mod_cast card
  rw [← mul_assoc]
  calc
    _ ≤ (2:ℝ)^count m b * (1/2:ℝ)^(count m b+m) :=
      mul_le_mul ht (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (surplus hb hm hk)) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_add,← mul_assoc,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul]

end Ramsey.Encoding
