module
public import Ramsey.CellDag.LossBound

/-! # Tail exponents paying for both the centres and all vertex labels -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

def bill (m : ℕ) := 2^m + (m*2^m+m)

theorem room (q : ℕ) (hq : 64 ≤ q) :
    100000000*(q+1)^2 ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_le_mul_right q h]

theorem roots_room (m : ℕ) (hm : 100000000 ≤ m) :
    3200*(2*m+1) ≤ 2^(roots m/100) := by
  let q := roots m/100
  have hp : 10000 ≤ roots m := Nat.le_sqrt.mpr hm
  have hq : 64 ≤ q := by unfold q; omega
  have hk : (roots m + 1)^2 ≤ (100*(q+1))^2 := Nat.pow_le_pow_left (by unfold q; omega) _
  have hx : m < (roots m + 1)^2 := Nat.lt_succ_sqrt' m
  refine le_trans ?_ (room q hq)
  nlinarith

theorem roots_slack (m : ℕ) (hm : 100000000 ≤ m) : 5 ≤ m - roots m := by
  have hp : 10000 ≤ roots m := Nat.le_sqrt.mpr hm
  have hq : roots m ^ 2 ≤ m := Nat.sqrt_le' m
  suffices roots m + 5 ≤ m by omega
  nlinarith [Nat.mul_le_mul_right (roots m) hp]

theorem paid {m p s : ℕ} (hm : 100000000 ≤ m) (h : 2*m + roots m/100 ≤ p + s*2) :
    3200 * 2^m * bill m ≤ 2^p * (2^s)^2 := by
  have hb : bill m ≤ (2*m+1) * 2^m := by
    unfold bill
    nlinarith [Nat.mul_le_mul_left m (Nat.one_le_two_pow (n:=m))]
  calc
    _ ≤ 3200 * 2^m * ((2*m+1)*2^m) := Nat.mul_le_mul_left _ hb
    _ = 3200*(2*m+1)*2^(2*m) := by rw [two_mul m, pow_add]; ring
    _ ≤ 2^(roots m/100)*2^(2*m) := Nat.mul_le_mul_right _ (roots_room m hm)
    _ = 2^(2*m + roots m/100) := by rw [mul_comm,pow_add]
    _ ≤ 2^(p+s*2) := Nat.pow_le_pow_right (by decide) h
    _ = _ := by rw [pow_add,pow_mul]

theorem pays {m L s : ℕ} (hp : 3200 * 2^m * bill m ≤ L * (2^s)^2) :
    4*(2*(L:ℝ)*2^m)*(bill m) ≤ ((L:ℝ) * (2:ℝ)^s / 20)^2 := by
  have h : (3200:ℝ)*2^m*(bill m) ≤ L*((2:ℝ)^s)^2 := by exact_mod_cast hp
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) L)]

theorem threshold {s : ℕ} (hs : 5 ≤ s) (l : ℕ) :
    (l:ℝ) + l * (2:ℝ)^s/20 ≤ l * (2:ℝ)^s/10 := by
  have h : (20:ℝ) ≤ 2^s := le_trans (b:=(2:ℝ)^5) (by norm_num)
    (pow_le_pow_right₀ (by norm_num) hs)
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) l)]

end Ramsey.CellDag
