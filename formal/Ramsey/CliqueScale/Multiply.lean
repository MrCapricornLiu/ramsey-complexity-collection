module
public import Ramsey.CliqueScale.PackingGoal

/-! # Packing products and the rounding loss -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueScale

open Real

variable {H k s b : ℕ} {D : ℕ → ℕ}

lemma times (H : ℕ) : ∏ j ∈ Icc 1 H, j = H.factorial := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega),ih,Nat.factorial_succ,mul_comm]

lemma product_num (h : ∀ j ∈ Icc 1 H, j^b ≤ k^(2*s)*D j) :
    H.factorial^b ≤ k^(2*s*H) * ∏ j ∈ Icc 1 H, D j := by
  have hm := prod_le_prod h
  rw [prod_pow,times,prod_mul_distrib,prod_const,Nat.card_Icc,
    Nat.add_sub_cancel, ← pow_mul] at hm
  exact hm

lemma total_gain (h : ∀ j ∈ Icc 1 H, j^b ≤ k^(2*s)*D j) :
    (H:ℝ)^(H*b) ≤ Real.exp (H*b:ℕ) * k^(2*s*H) * (∏ j ∈ Icc 1 H, D j:ℕ) := by
  have h1 : (H:ℝ)^H ≤ Real.exp H * H.factorial := (div_le_iff₀
    (show (0:ℝ) < H.factorial by exact_mod_cast Nat.factorial_pos H)).mp
        (Real.pow_div_factorial_le_exp H (by positivity) H)
  have h2 : (H.factorial:ℝ)^b ≤ (k:ℝ)^(2*s*H) * (∏ j ∈ Icc 1 H, D j:ℕ) := by
    exact_mod_cast product_num h
  rw [pow_mul, mul_assoc, Nat.cast_mul,mul_comm (H:ℝ), Real.exp_nat_mul]
  apply (pow_le_pow_left₀ (by positivity) h1 b).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma loss (hk : 0 < k) (hh : 0 < H) (hl : H ≤ k)
    (hs : (s:ℝ)*H*Real.log k ≤ 4000*k)
    (hb : 0 < s)
    (h : ∀ j ∈ Icc 1 H, j^(k/H) ≤ k^(2*s)*D j) :
    ((H:ℝ)/Real.exp 12001)^k ≤ (∏ j ∈ Icc 1 H, D j:ℕ) := by
  let Z : ℕ := ∏ j ∈ Icc 1 H, D j
  have hke : (k:ℝ)^(2*s*H+H) ≤ Real.exp (12000 * (k:ℝ)) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (mul_nonneg (Nat.cast_nonneg H)
      (Real.log_natCast_nonneg k))]
  have he : Real.exp (↑(H*(k/H)):ℝ) ≤ Real.exp k :=
    Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_div_le k H)
  rw [div_pow,div_le_iff₀ (by positivity), ← Real.exp_nat_mul,mul_comm (↑Z:ℝ)]
  calc
    _ ≤ (H:ℝ)^(H*(k/H)+H) := pow_le_pow_right₀ (by exact_mod_cast hh)
      (by simpa [mul_comm H (k/H)] using (Nat.lt_div_mul_add (a:=k) hh).le)
    _ ≤ (Real.exp (H*(k/H):ℕ) * k^(2*s*H) * Z) * (k:ℝ)^H := by
      rw [pow_add]
      exact mul_le_mul (total_gain h) (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hl) H) (by positivity) (by positivity)
    _ = Real.exp (H*(k/H):ℕ) * (k:ℝ)^(2*s*H+H) * Z := by rw [pow_add]; ring
    _ ≤ Real.exp k * Real.exp (12000 * k) * Z := by gcongr
    _ = _ := by rw [←Real.exp_add, show (k:ℝ)+12000*k = k*12001 by ring]

end Ramsey.CliqueScale
