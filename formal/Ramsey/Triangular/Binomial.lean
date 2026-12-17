module
public import Ramsey.Triangular.Scale
public import Ramsey.Triangular.LoadGoal

/-! # Binomial costs at a fixed pair and for arbitrary sets -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

namespace Scale
variable {t r n : ℕ} {D A : ℝ} (s : Scale t r n D A)
include s

theorem count (k : ℕ) :
    (n.choose k : ℝ) ≤ (Real.exp 1)^(t-k)*two ((k:ℝ)*arg t r A) := by
  refine (Nat.choose_le_pow_div k n).trans ?_
  have he : Real.exp t ≤ Real.exp 1 ^ (t-k) * Real.exp 1 ^ k := by
    rw [← pow_add, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.mpr (by exact_mod_cast (show t ≤ t-k+k by omega))
  have hf := (Real.pow_div_factorial_le_exp t (Nat.cast_nonneg _) k).trans he
  have hh := pow_le_pow_left₀ s.npos.le s.approx k
  apply le_trans (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _))
  rw [target,mul_pow,div_pow, mul_comm (k:ℝ), ←tpow]
  have hff := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp hf
  rw [div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hff (tp (arg t r A) |>.le |> fun h =>
    pow_nonneg h k) using 1
  ring

theorem tot :
    (n.choose t : ℝ) ≤ two (((r:ℝ)+1)*edges t + (r+1)*t) := by
  apply le_trans (s.count t)
  rw [Nat.sub_self,pow_zero,one_mul]
  apply tm
  rw [epoly]
  have h := mul_le_mul_of_nonneg_left s.arg_hi s.hp.le
  unfold alpha at h
  linarith

theorem paid : (100:ℝ)*r + 100*bits t ≤ loss t r A := by
  have hr := s.rp
  have hl := s.left
  have ha : bits t ≤ bits t ^ 2 := by nlinarith
  have hb : (1:ℝ) ≤ bits t ^ 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  have hk := mul_le_mul_of_nonneg_right hr (sq_nonneg (bits t))
  linarith only [ha,hm,hk,hl,s.lost]

theorem base :
    (n.choose (t-2) : ℝ) ≤ two (((r:ℝ)+1)*edges t - 11*loss t r A) := by
  apply le_trans (s.count _)
  have ht : 2 ≤ t := by have := s.tt; omega
  rw [show t-(t-2) = 2 by omega]
  have he : Real.exp 1 ^ 2 ≤ two 4 := by
    rw [show two 4 = 16 by norm_num [two,Real.rpow_ofNat]]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  apply le_trans (mul_le_mul_of_nonneg_right he (tp _).le)
  rw [← ta]
  apply tm
  rw [Nat.cast_sub ht,Nat.cast_ofNat,epoly]
  have h0 : 0 < loss t r A := by linarith [s.paid,s.rp,s.left]
  have hl : 32*loss t r A / t ≤ loss t r A := by
    rw [div_le_iff₀ s.hp]
    nlinarith [s.tr]
  unfold arg alpha
  rw [div_le_iff₀ s.hp] at hl
  field_simp [s.hp]
  linarith [mul_le_mul_of_nonneg_left (s.paid) s.hp.le,
    mul_le_mul_of_nonneg_left s.rp s.hp.le,
    mul_le_mul_of_nonneg_left s.left s.hp.le, s.hp]

end Scale

theorem choose_ratio {n t j d : ℕ} (ht : 2*t ≤ n) (hj : j+d ≤ t) :
    (n.choose j : ℝ) ≤ ((2:ℝ)*t/n)^d * (n.choose (j+d) : ℝ) := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hstep : (n.choose j : ℝ) ≤ (2:ℝ)*t/n*(n.choose (j+1) : ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hn]
      exact_mod_cast (show n.choose j * n ≤ 2*t*n.choose (j+1) by
        calc
          _ ≤ n.choose j * (2*(n-j)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2*(n.choose (j+1)*(j+1)) := by rw [Nat.choose_succ_right_eq]; ring
          _ ≤ 2*(n.choose (j+1)*t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
          _ = _ := by ring)
    apply le_trans hstep
    rw [pow_succ',mul_assoc,show j+d.succ = j+1+d by omega]
    exact mul_le_mul_of_nonneg_left (ih (j := j+1) (by omega)) (by positivity)

namespace Scale
variable {t r n : ℕ} {D A : ℝ} (s : Scale t r n D A)
include s

theorem choices {k : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) :
    growth t n k ≤ two ((((r:ℝ)+1)*edges t - 11*loss t r A) +
      ((k:ℝ)-2)*(4*bits t - Real.logb 2 n)) := by
  have h1 : (((t^2+2).choose (k-2)):ℝ) ≤ (((t:ℝ)^2+2))^(k-2) := by
    exact_mod_cast Nat.choose_le_pow (t^2+2) (k-2)
  have h2 := choose_ratio (j := t-k) (d := k-2) s.long (by omega)
  rw [show t-k+(k-2)=t-2 by omega] at h2
  refine le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) ?_
  rw [←mul_assoc,←mul_pow,ta,mul_comm (_-2),← show ((k-2:ℕ):ℝ) = (k:ℝ)-2 by
    rw [Nat.cast_sub hk,Nat.cast_ofNat],← tpow,mul_comm _ (two _ ^ _)]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) s.base (by positivity) (pow_nonneg (tp _).le _)
  rw [td,log_id s.npos,← mul_div_assoc,← show ((4:ℕ):ℝ) = 4 by norm_num]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (power_bits t 4)
  have hq : (t:ℝ)^2+2 ≤ 2*(t:ℝ)^2 := by nlinarith [s.tr]
  have hf : (4:ℝ) ≤ t := by linarith [s.tr]
  linarith [mul_le_mul_of_nonneg_right hq s.hp.le, mul_le_mul_of_nonneg_right hf
    (pow_nonneg s.hp.le 3)]

end Scale

end Ramsey.Triangular
