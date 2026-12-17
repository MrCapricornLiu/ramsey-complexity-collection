module
public import Ramsey.Exposure.Orbit

/-! # Explicit uniform thresholds for the history estimates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n k s : ℕ} {b : ℝ}

def horizon : ℕ := 1024

/-- All estimates below are simultaneous, with the same threshold
even when the number of layers grows with t. -/
structure Setup (t r n : ℕ) (b : ℝ) : Prop where
  huge : 2^horizon ≤ t
  layers : 2 ≤ r
  ambient : t ≤ n
  density : two (49/100*(r:ℝ)*t) ≤ (n:ℝ)
  buffer : 65536*(r:ℝ)*(bits t)^2 ≤ b

theorem below_power (m : ℕ) (h : 128 ≤ m) : (100000000*m)^2 ≤ 2^(m-1) := by
  induction m, h using Nat.le_induction with
  | base => norm_num
  | succ m h ih =>
    have he : m+1-1 = m-1+1 := by omega
    rw [he,pow_succ 2 (m-1)]
    nlinarith

namespace Setup
variable (p : Setup t r n b)
include p

theorem size : 1024 ≤ t := by
  have := p.huge
  exact (show horizon ≤ 2^horizon from Nat.lt_two_pow_self.le).trans this

theorem ht : 2 ≤ t := by have := p.size; omega
theorem tpos : (0:ℝ) < t := by exact_mod_cast (show 0 < t by have := p.ht; omega)
theorem one_t : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by have := p.ht; omega)
theorem npos : (0:ℝ) < n := p.tpos.trans_le (by exact_mod_cast p.ambient)
theorem rpos : (0:ℝ) < r := by exact_mod_cast (show 0 < r by have := p.layers; omega)
theorem one_r : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by have := p.layers; omega)

theorem digits : 1024 ≤ Nat.clog 2 t := by
  have h := Nat.clog_mono_right 2 p.huge
  rw [Nat.clog_pow _ _ (by decide)] at h
  exact h

theorem one_bits : 1 ≤ bits t := by
  unfold bits
  exact_mod_cast (show 1 ≤ Nat.clog 2 t by have := p.digits; omega)

theorem fine : 100000000 * bits t ≤ Real.sqrt t := by
  have he := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < t from p.ht)
  have h := below_power (Nat.clog 2 t) (by have := p.digits; omega)
  apply Real.le_sqrt_of_sq_le
  unfold bits
  exact_mod_cast h.trans he.le

theorem root_lb : 100000000 ≤ Real.sqrt t := by linarith [p.fine,p.one_bits]

theorem short_card (hk : short t k) : k ≤ t := by
  have ht := Real.sq_sqrt p.tpos.le
  unfold short at hk
  have he : (k:ℝ) ≤ t := by nlinarith [p.root_lb]
  exact_mod_cast he

theorem big_buffer : 65536*(r:ℝ) ≤ b := by
  have hi : 1 ≤ (bits t)^2 := one_le_pow₀ p.one_bits
  exact (le_mul_of_one_le_right (by positivity) hi).trans p.buffer

theorem bpos : 0 < b := (mul_pos (by norm_num : (0:ℝ) < 65536) p.rpos).trans_le p.big_buffer

theorem charge (hk : short t k) (hl : 2 ≤ k) :
    overhead t r k + bits t * ((20*r*k:ℕ):ℝ) ≤ (r:ℝ)*t/32 := by
  have ht := Real.sq_sqrt p.tpos.le
  have h₁ : 800*((k:ℝ)*bits t) ≤ t := by
    have he := mul_le_mul (show (k:ℝ) ≤ 17000*Real.sqrt t from hk) p.fine
      (mul_nonneg (by norm_num) (bits_nn t)) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    nlinarith
  have h₂ : (r:ℝ)*k ≤ r*k*bits t :=
    le_mul_of_one_le_right (by positivity) p.one_bits
  have h₃ : (k:ℝ)*bits t ≤ r*(k*bits t) :=
    le_mul_of_one_le_left (mul_nonneg (by positivity) (bits_nn t)) p.one_r
  have h₄ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) r)
  have h₅ := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ k by exact_mod_cast hl)
    (Nat.cast_nonneg (α:=ℝ) r)
  unfold overhead
  push_cast
  linarith only [h₂,h₃,h₄,h₅]

theorem two_fee : 2 * overhead t r 2 ≤ b/8 := by
  have h : bits t ≤ (bits t)^2 := by nlinarith [p.one_bits]
  have hi : bits t ≤ r*(bits t)^2 :=
    h.trans (le_mul_of_one_le_left (sq_nonneg _) p.one_r)
  unfold overhead
  push_cast
  linarith only [p.buffer,p.big_buffer,hi,bits_nn t,p.rpos]

/-- A fixed fraction of t is enough, since t itself is large. -/
theorem target :
    two (12*(r:ℝ)*t) ≤ (t:ℝ)^(12*r*(t/512)) := by
  have h : t ≤ 1024*(t/512) := by have := p.size; omega
  have he : two (horizon:ℝ) ≤ (t:ℝ) := by
    rw [two_nat]
    exact_mod_cast p.huge
  apply le_trans _ (pow_le_pow_left₀ (nn _) he _)
  rw [← two_mul_nat]
  apply mono
  unfold horizon
  push_cast
  have hi := mul_le_mul_of_nonneg_left
    (show (t:ℝ) ≤ 1024*((t/512:ℕ):ℝ) by exact_mod_cast h) (Nat.cast_nonneg (α:=ℝ) r)
  linarith only [hi]

end Setup

end Ramsey.Exposure
