module
public import Ramsey.CellRank.Slopes

/-! # Concavity, doubling and the dyadic interpolation formula -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellRank
open Parity CellTree CellBasis CellDag


/-- The discrete primitive of the dyadic slopes starts at the origin. -/
def profile (d m : ℕ) : ℚ := ∑ i ∈ range m, slopeAt d i

theorem profile_empty (d : ℕ) : profile d 0 = 0 := by simp [profile]

theorem profile_one (d : ℕ) : profile d 1 = 1 := by simp [profile,slopeAt_zero]

theorem profile_zero_degree {m : ℕ} (h : 0 < m) : profile 0 m = 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [profile,sum_range_succ']
  simp [slopeAt,dyadicSlope_zero]

theorem profile_step (d m : ℕ) :
    profile d (m+1) = profile d m + slopeAt d m := sum_range_succ _ _

theorem profile_twice (d m : ℕ) :
    profile (d+1) (2*m) = profile (d+1) m + profile d m := by
  induction m with
  | zero => simp [profile_empty]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,profile_step,profile_step,ih,
      add_assoc,slopeAt_add,profile_step,profile_step]
    ring

theorem profile_pow (d j : ℕ) : profile d (2^j) = volume j d := by
  induction j generalizing d with
  | zero => simp [profile_one,volume_dim_zero]
  | succ j ih =>
    cases d with
    | zero => rw [profile_zero_degree (by positivity),volume_zero,Nat.cast_one]
    | succ d =>
      rw [pow_succ',profile_twice,ih,ih,volume_pascal,Nat.cast_add]

theorem profile_add (d a b : ℕ) :
    profile d (a+b) = profile d a + ∑ i ∈ range b, slopeAt d (a+i) :=
  sum_range_add _ _ _

/-- Concavity bounds the increment on [a,a+b] by that on [b,2b]. -/
theorem profile_split (d : ℕ) {a b : ℕ} (h : b ≤ a) :
    profile (d+1) (a+b) ≤ profile (d+1) a + profile d b := by
  have he := profile_twice d b
  rw [two_mul,profile_add] at he
  rw [profile_add,← add_left_cancel he]
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    slopeAt_antitone (d+1) (Nat.add_le_add_right h i))

theorem slopeAt_average (d m j : ℕ) :
    (m : ℚ) * slopeAt d (m+j) ≤ profile d m := by
  calc
    _ = ∑ _ ∈ range m, slopeAt d (m+j) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ profile d m := sum_le_sum fun i hi =>
      slopeAt_antitone d ((mem_range.mp hi).le.trans (Nat.le_add_right _ _))

/-- The average slope decreases, in cross-multiplied form, even at m = 0. -/
theorem profile_ratio (d : ℕ) {m N : ℕ} (h : m ≤ N) :
    profile d N * m ≤ N * profile d m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [profile_add,Nat.cast_add,mul_comm,add_mul,mul_add]
  apply add_le_add le_rfl
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ range k, profile d m := sum_le_sum fun j _ => slopeAt_average d m j
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end Ramsey.CellRank
