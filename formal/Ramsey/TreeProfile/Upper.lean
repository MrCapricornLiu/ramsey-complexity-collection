module
public import Ramsey.TreeProfile.Scale

/-! # From sparse and prefix searches to the small-budget upper bound -/

@[expose] public section
noncomputable section
open Function Finset Filter BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical BigOperators

namespace Ramsey.TreeProfile

variable {m L n : ℕ}

theorem part_log (hm : 8 ≤ m) : (partBits m:ℝ) ≤ Real.logb 2 m := by
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply (Real.le_logb_iff_rpow_le (by norm_num) hpos).mpr
  rw [Real.rpow_natCast]
  have h := (part_window hm).1
  exact_mod_cast (show 2^partBits m ≤ m by omega)

theorem many_changes (hm : 64 ≤ m) (hL : L ≤ 2*(2^partBits m)^2)
    (p : Names m) (hp : p.support.card ≤ L) :
    ∃ n ≤ 2^(32*m*(2*partBits m + 1)), n ∈ costs p := by
  obtain ⟨hlo,hhi,hd⟩ := part_window (by omega : 8 ≤ m)
  have hd' : 3 ≤ partBits m := Nat.le_log_of_pow_le (by decide) (by omega)
  have hms : m ≤ 2^(2*partBits m + 1) := by
    calc
      _ ≤ 2^partBits m * 2^4 := by omega
      _ = 2^(partBits m + 4) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : p.support.card ≤ 2^(2*partBits m + 1) := by
    apply hp.trans
    rw [pow_succ',mul_comm 2 (partBits m),pow_mul]
    exact hL
  have hd₀ : partBits m ≤ m := by omega
  obtain ⟨n,hn,ht⟩ := Branch.sparse_tree (G := instanceGraph p)
    (Fin.castLE hd₀) p (fun _ _ he hn => hn (funext he)) (by omega) hs (by omega)
    hms (by omega)
  exact ⟨n,hn,_,ht⟩

theorem upper_nat (up : UpperGoal) (hm : 64 ≤ m) (hL : L ≤ 2*(2^partBits m)^2)
    (p : Names m) (hp : p.support.card ≤ L) :
    ∃ n ≤ 2^(2048*(m + min L (2^partBits m)*partBits m)), n ∈ costs p := by
  obtain ⟨hlo,hhi,_⟩ := part_window (by omega : 8 ≤ m)
  by_cases he : L < 2^partBits m
  · obtain ⟨n,hn,ht⟩ := up m (by omega) L he p hp
    refine ⟨n,hn.trans (Nat.pow_le_pow_right (by decide) ?_),ht⟩
    rw [min_eq_left he.le,Nat.mul_add L,mul_one]
    omega
  · obtain ⟨n,hn,ht⟩ := many_changes hm hL p hp
    refine ⟨n,hn.trans (Nat.pow_le_pow_right (by decide) ?_),ht⟩
    rw [min_eq_right (le_of_not_gt he)]
    have hmul := Nat.mul_le_mul_right (partBits m) hhi.le
    nlinarith

theorem small_upper (up : UpperGoal) (hm : 64 ≤ m) (hL : L ≤ 2*(2^partBits m)^2)
    (p : Names m) (hp : p.support.card ≤ L) :
    ∃ n ∈ costs p, (n:ℝ) ≤ (2:ℝ)^(2048 * smallScale m L) := by
  obtain ⟨n,hn,ht⟩ := upper_nat up hm hL p hp
  refine ⟨n,ht,(Nat.cast_le.mpr hn).trans ?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simp only [smallScale,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (part_log (by omega)) (Nat.cast_nonneg _))) (by norm_num)

end Ramsey.TreeProfile
