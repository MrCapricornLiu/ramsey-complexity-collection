module
public import Ramsey.ExpansionEnd.Realize

/-! # Dyadic choice of suffix length and a uniform scale factor -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.ExpansionEnd
open Palette Palette.Maximum Expansion BinaryRamsey

variable {m a L C D u : ℕ}

def factor (C : ℕ) : ℝ := (1048576*(C:ℝ))⁻¹

theorem factor_pos (hc : 1 ≤ C) : 0 < factor C := by
  have : 0 < C := hc
  unfold factor
  positivity

theorem part_scale (hm : 8 ≤ m) : 8*2^partBits m ≤ m ∧ m < 16*2^partBits m := by
  have h₁ := Nat.pow_log_le_self 2 (show m/8 ≠ 0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m/8)
  rw [pow_succ] at h₂
  unfold partBits
  omega

theorem dyadic (hl : L < 2^(partBits m+u)) : target m L ≤ ((m*(u+2):ℕ):ℝ) := by
  let d := partBits m
  have hc : (L:ℝ) / (2:ℝ)^d ≤ 2^u := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm,← pow_add]
    exact_mod_cast hl.le
  have h : 1 + (L:ℝ)/(2:ℝ)^d ≤ 2^(u+1) := by
    rw [pow_succ]
    linarith only [hc, one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=u)]
  have hh : Real.logb 2 (1 + (L:ℝ)/(2:ℝ)^d) ≤ ((u+1:ℕ):ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
    exact h
  unfold target
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change 1 + Real.logb 2 (1 + (L:ℝ)/(2:ℝ)^d) ≤ _
  push_cast at hh ⊢
  linarith

theorem scale_small (hc : 1 ≤ C) (hl : L < 2^(partBits m+15)) (hd : 2*m ≤ D) :
    factor C * target m L ≤ (D:ℝ) := by
  have hp : 0 < C := hc
  apply (inv_mul_le_iff₀ (show 0 < 1048576*(C:ℝ) by positivity)).mpr
  apply (dyadic hl).trans
  have h : m*(15+2) ≤ 1048576*C*D := by
    rw [mul_assoc]
    have := Nat.mul_le_mul_right D hc
    omega
  exact_mod_cast h

theorem quotient (hc : 1 ≤ C) {c : ℕ} (hm : m < 16*c) (hr : 512 ≤ c/C) :
    m ≤ 16384*C*(c/C/512) := by
  have h := Nat.lt_mul_div_succ c hc
  calc
    _ ≤ 16*(C*(c/C+1)) := hm.le.trans (Nat.mul_le_mul_left _ h.le)
    _ ≤ 16*(C*(1024*(c/C/512))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem scale_large (hc : 1 ≤ C) (hm : m < 16*2^partBits m) (hr : 512 ≤ 2^partBits m/C)
    (hl : L < 2^(partBits m+(a+8))) (hd : 2^partBits m/C/512*(a/32+1) ≤ D) :
    factor C * target m L ≤ (D:ℝ) := by
  have hp : 0 < C := hc
  apply (inv_mul_le_iff₀ (show 0 < 1048576*(C:ℝ) by positivity)).mpr
  apply (dyadic hl).trans
  have h : m*(a+8+2) ≤ 1048576*C*D := by
    calc
      _ ≤ (16384*C*(2^partBits m/C/512)) * (64*(a/32+1)) :=
        Nat.mul_le_mul (quotient hc hm hr) (by omega)
      _ = 1048576*C*(2^partBits m/C/512*(a/32+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  exact_mod_cast h

/-- Above the constant multiple of the palette, spend at most
2^(d+6+a+1) names on the exchanges. -/
theorem choose_width (hm : 8*2^partBits m ≤ m)
    (hl : 2^(partBits m+15) ≤ L) (hu : L < 2*(2^partBits m)^2) :
    ∃ a : ℕ, 8 ≤ a ∧ partBits m + (partBits m+6+a) ≤ m ∧
      2^(partBits m+6+a+1) ≤ L ∧ L < 2^(partBits m+(a+8)) := by
  let s := Nat.log 2 L
  let d := partBits m
  have hn : L ≠ 0 := (lt_of_lt_of_le (by positivity) hl).ne'
  have h₁ : d+15 ≤ s := Nat.le_log_of_pow_le (by decide) hl
  have h₂ : s < d+d+1 := Nat.log_lt_of_lt_pow hn (by rw [pow_succ',pow_add,← sq]; exact hu)
  let a := s-d-7
  have h₃ : d+1 ≤ 2^d := Nat.lt_two_pow_self
  change 8*2^d ≤ m at hm
  change ∃ a, 8 ≤ a ∧ d+(d+6+a) ≤ m ∧ 2^(d+6+a+1) ≤ L ∧ L < 2^(d+(a+8))
  refine ⟨a,by unfold a; omega,by unfold a; omega,?_,?_⟩
  · rw [show d+6+a+1 = s by unfold a; omega]
    exact Nat.pow_log_le_self _ hn
  rw [show d+(a+8) = s+1 by unfold a; omega]
  exact Nat.lt_pow_succ_log_self (by decide) _

end Ramsey.ExpansionEnd
