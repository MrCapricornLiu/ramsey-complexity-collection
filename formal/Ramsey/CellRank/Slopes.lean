module
public import Ramsey.CellRank.Basic

/-! # Dyadic slopes of the concave rank profile -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellRank
open Parity CellTree CellBasis CellDag


theorem volume_zero (n : ℕ) : volume n 0 = 1 := by
  simp [volume]

theorem volume_dim_zero (d : ℕ) : volume 0 d = 1 := by
  rw [volume,sum_range_succ']
  simp

theorem volume_degree_step (n d : ℕ) : volume n (d+1) = volume n d + n.choose (d+1) := by
  rw [volume,sum_range_succ]
  rfl

theorem volume_pascal (n d : ℕ) :
    volume (n+1) (d+1) = volume n (d+1) + volume n d := by
  unfold volume
  rw [sum_range_succ' _ (d+1)]
  simp_rw [Nat.choose_succ_succ,sum_add_distrib]
  rw [sum_range_succ' (Nat.choose n) (d+1),Nat.choose_zero_right,Nat.choose_zero_right]
  simp only [Nat.succ_eq_add_one]
  omega

theorem volume_double (n d : ℕ) : volume (n+1) d ≤ volume n d * 2 := by
  cases d with
  | zero => simp [volume_zero]
  | succ d =>
    rw [volume_pascal,volume_degree_step]
    omega

/-- The slope between (2^j, volume j d) and (2^(j+1), volume (j+1) d). -/
def dyadicSlope (d j : ℕ) : ℚ :=
  ((volume (j+1) d : ℚ) - volume j d) / 2^j

theorem dyadicSlope_zero (j : ℕ) : dyadicSlope 0 j = 0 := by
  simp [dyadicSlope,volume_zero]

theorem dyadicSlope_succ (d j : ℕ) :
    dyadicSlope (d+1) j = (volume j d : ℚ) / 2^j := by
  simp [dyadicSlope,volume_pascal]

theorem dyadicSlope_antitone (d : ℕ) : Antitone (dyadicSlope d) := by
  apply antitone_nat_of_succ_le
  intro j
  cases d with
  | zero => simp [dyadicSlope_zero]
  | succ d =>
    rw [dyadicSlope_succ,dyadicSlope_succ,pow_succ,div_mul_eq_div_div,
      div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
    exact_mod_cast volume_double j d

theorem dyadicSlope_add (d j : ℕ) :
    dyadicSlope (d+1) (j+1) + dyadicSlope (d+1) (j+1) =
      dyadicSlope (d+1) j + dyadicSlope d j := by
  rw [dyadicSlope_succ,dyadicSlope_succ,dyadicSlope,pow_succ]
  field_simp
  ring

def slopeAt (d i : ℕ) : ℚ := if i = 0 then 1 else dyadicSlope d (Nat.log 2 i)

theorem slopeAt_zero (d : ℕ) : slopeAt d 0 = 1 := by simp [slopeAt]

theorem slopeAt_one (d : ℕ) : slopeAt (d+1) 1 = 1 := by
  simp [slopeAt,dyadicSlope_succ,volume_dim_zero]

theorem slopeAt_antitone (d : ℕ) : Antitone (slopeAt d) := by
  apply antitone_nat_of_succ_le
  intro i
  rcases i with _|i
  · cases d with
    | zero => simp [slopeAt,dyadicSlope_zero]
    | succ d => rw [slopeAt_zero,slopeAt_one]
  · simp only [slopeAt,Nat.succ_ne_zero,ite_false]
    exact dyadicSlope_antitone d (Nat.log_mono_right (Nat.le_succ _))

theorem log_double_add_one {i : ℕ} (hi : i ≠ 0) :
    Nat.log 2 (2*i+1) = Nat.log 2 i + 1 := by
  have he : (2*i+1)/2 = i := by omega
  have h₁ := Nat.log_div_base 2 (2*i+1)
  rw [he] at h₁
  have h₂ : Nat.log 2 i + 1 ≤ Nat.log 2 (2*i+1) := by
    rw [← Nat.log_mul_base (by decide : 1 < 2) hi]
    exact Nat.log_mono_right (by omega)
  omega

theorem slopeAt_add (d i : ℕ) :
    slopeAt (d+1) (2*i) + slopeAt (d+1) (2*i+1) = slopeAt (d+1) i + slopeAt d i := by
  by_cases hi : i = 0
  · subst i
    simp [slopeAt_zero,slopeAt_one]
  · have he : Nat.log 2 (2*i) = Nat.log 2 i + 1 := by
      rw [mul_comm,Nat.log_mul_base (by decide) hi]
    have hn : 2*i ≠ 0 := by omega
    simp only [slopeAt,hn,hi,Nat.succ_ne_zero,ite_false,log_double_add_one hi,he]
    exact dyadicSlope_add _ _

end Ramsey.CellRank
