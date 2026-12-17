module
public import Ramsey.Prune.Random

/-! # Numerical estimates for the two moment bounds -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.PruneRandom
open Signed Prune
open Guards (mark mark_of mark_not mark_nonneg mark_mono mark_union avg_product)

variable {r n t p : ℕ}

/-- We keep the dependence on n in the tail for the neighbourhood tests.
There is no upper bound on n in the hypotheses. -/
def order (t : ℕ) := 2^(3*t)

theorem entropy_pos (s : Prune.Scale r n t p) : 1 ≤ p :=
  le_trans (show 0 < 2^(10*t) by positivity) s.entropy

theorem n_large (s : Prune.Scale r n t p) : 2^(128*t) ≤ n := by
  apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
  rw [← pow_mul,show 128*t*2 = 256*t by omega]
  exact (Nat.le_mul_of_pos_right _ (entropy_pos s)).trans s.width

theorem n_two (s : Prune.Scale r n t p) : 2 ≤ n :=
  (Nat.le_self_pow (by have := s.large; omega) _).trans (n_large s)

theorem order_large (s : Prune.Scale r n t p) :
    r + (r*r + r) + (t+1) ≤ order t := by
  have h := s.positions
  have ht : t + 1 ≤ 2^t := Nat.lt_two_pow_self
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ 2*t)
  have h₂ : r*r ≤ 2^(2*t) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul h h
  have h₃ : 4 ≤ 2^t := by
    have ha := s.large
    omega
  calc
    _ ≤ 2^(2*t) * 4 := by omega
    _ ≤ 2^(2*t) * 2^t := Nat.mul_le_mul_left _ h₃
    _ = order t := by rw [← pow_add,order,show 2*t+t = 3*t by omega]

theorem toggle_scale (s : Prune.Scale r n t p) :
    (4*((2*order t : ℕ):ℝ) / (n:ℝ))^2 ≤
      (1/(n:ℝ)) * ((1/2:ℝ)^(5*t))^4 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide : 0 < 2) (n_two s))
  have hb : (4*((2*order t : ℕ):ℝ))^2 * ((2:ℝ)^(5*t))^4 ≤ (n:ℝ) := by
    have he : (4*(2*order t))^2 * ((2:ℕ)^(5*t))^4 ≤ n := by
      rw [order,← Nat.mul_assoc,show (4:ℕ)*2 = 2^3 by decide,← pow_add,
        ← pow_mul,← pow_mul,← pow_add]
      exact (Nat.pow_le_pow_right (by decide)
        (by have := s.large; omega)).trans (n_large s)
    exact_mod_cast he
  rw [one_div_pow (2:ℝ)]
  field_simp
  rwa [mul_pow] at hb

theorem tensor_scale (s : Prune.Scale r n t p) :
    4*(p:ℝ) / (n:ℝ)^2 ≤ ((1/2:ℝ)^(64*t))^2 * (1/2:ℝ)^8 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide : 0 < 2) (n_two s))
  have hb : 4 * 2^(64*t*2+8) * p ≤ n^2 := by
    refine (Nat.mul_le_mul_right _ ?_).trans s.width
    rw [show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := s.large; omega)
  have hh : 4 * (2:ℝ)^(64*t*2+8) * p ≤ (n:ℝ)^2 := by exact_mod_cast hb
  rw [← pow_mul,← pow_add,one_div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [mul_right_comm]
  exact hh

theorem loss (t q : ℕ) :
    (2:ℝ)^(8*t*q) * ((1/2:ℝ)^(64*t))^q ≤ (1/2:ℝ)^(48*t*q) := by
  rw [← pow_mul,show 64*t*q = 8*t*q+56*t*q by ring,pow_add,← mul_assoc,← mul_pow]
  norm_num
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

theorem double_half (t : ℕ) :
    (1/2:ℝ)^(t+1) + (1/2:ℝ)^(t+1) = (1/2:ℝ)^t := by
  rw [pow_succ]
  ring

end Ramsey.PruneRandom
