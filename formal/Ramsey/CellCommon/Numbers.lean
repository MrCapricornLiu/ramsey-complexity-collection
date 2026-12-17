module
public import Ramsey.CellDag.RandomGoal

/-! # A finite bound for the common-neighbour tail -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellCommon
open BinaryRamsey CellDag

variable {m : ℕ}

theorem cube_growth {k : ℕ} (h : 32 ≤ k) : 216 * k^3 ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have hc : (k+1)^3 ≤ k^3 * 2 := by
      nlinarith [Nat.mul_le_mul_right (k^2) h,Nat.mul_le_mul_right k h]
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ hc).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right 2 ih)

theorem scale_bound (h : 64 ≤ m) :
    4 * (2^m * m) * (m * roots m + m) ≤ (2^(m - roots m))^2 := by
  let k := m/2
  have hk : 32 ≤ k := by unfold k; omega
  have hm : m ≤ 3*k := by unfold k; omega
  have hr : roots m ≤ m := Nat.sqrt_le_self _
  have hr' : 4 * roots m ≤ m := by
    by_cases h' : 4 ≤ roots m
    · exact (Nat.mul_le_mul_right _ h').trans (Nat.sqrt_le _)
    · omega
  have he : m+k ≤ (m-roots m)*2 := by unfold k; omega
  have hp : m*roots m+m ≤ 2*m^2 := by
    nlinarith [Nat.mul_le_mul_left m hr]
  calc
    _ ≤ 4 * (2^m * m) * (2*m^2) := Nat.mul_le_mul_left _ hp
    _ = 2^m * (8*m^3) := by ring
    _ ≤ 2^m * (8*(3*k)^3) := by gcongr
    _ = 2^m * (216*k^3) := by ring
    _ ≤ 2^m * 2^k := Nat.mul_le_mul_left _ (cube_growth hk)
    _ ≤ _ := by rw [← pow_add,← pow_mul]; exact Nat.pow_le_pow_right (by decide) he

theorem scale_real (h : 64 ≤ m) :
    4 * ((2:ℝ)^m * m) * (↑(m * roots m + m) : ℝ) ≤ ((2:ℝ)^(m - roots m))^2 := by
  exact_mod_cast scale_bound h

theorem mean_slack {N : ℕ} (h : N ≤ 2^m) :
    (N:ℝ) / 2^(roots m) + 2^(m-roots m) ≤ 2^(largeWidth m) := by
  have hr : roots m ≤ m := Nat.sqrt_le_self _
  have he : (2:ℝ)^(m-roots m) * 2^(roots m) = 2^m := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have hh : (N:ℝ) / 2^(roots m) ≤ 2^(m-roots m) := by
    rw [div_le_iff₀ (by positivity),he]
    exact_mod_cast h
  rw [largeWidth,pow_add]
  linarith [show 0 ≤ (2:ℝ)^(m-roots m) by positivity]

theorem card_vert (m : ℕ) : Fintype.card (Vert m) = 2^m := by simp [Vert]

theorem root_sets_le (m : ℕ) :
    Fintype.card {T : Finset (Vert m) // T.card = roots m} ≤ 2 ^ (m * roots m) := by
  rw [Fintype.card_finset_len,card_vert,pow_mul]
  exact Nat.choose_le_pow _ _

theorem permutations_le (m : ℕ) :
    Fintype.card (Equiv.Perm (Vert m)) ≤ 2 ^ (m * 2^m) := by
  rw [Fintype.card_perm,card_vert,pow_mul]
  exact Nat.factorial_le_pow _

theorem absorb_power {N a b : ℕ} (h : N ≤ 2^a) :
    (N:ℝ) * (1/2:ℝ)^(a+b) ≤ (1/2:ℝ)^b := by
  have h' : (N:ℝ) ≤ 2^a := by exact_mod_cast h
  rw [pow_add,← mul_assoc,one_div,inv_pow,← div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr h')

end Ramsey.CellCommon
