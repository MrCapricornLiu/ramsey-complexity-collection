module
public import Ramsey.Implant.Class

/-! # A uniform high-probability event for all colors and all enlargements -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ} {J : Finset ι}

def optionBits (b k : ℕ) := b + ((b+1)*k + (b+b)*k)

theorem options (hj : J.card ≤ b) :
    Fintype.card (Options J (Vert b)) ≤ 2 ^ optionBits b (Fintype.card ι) := by
  simp only [Options,Pattern,Adjust,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Vert,Fintype.card_fin]
  have hh : 2^b+1 ≤ 2^(b+1) := by
    rw [pow_succ,mul_two]; have := Nat.two_pow_pos b; omega
  unfold optionBits
  rw [pow_add,pow_add,pow_mul,pow_mul,pow_add (2:ℕ) b b]
  gcongr

theorem afford {k : ℕ} (hb : 512 ≤ b) (hk : k ≤ b^2) :
    optionBits b k + 8*b ≤ 2^(b/2) := by
  have h₂ := Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ 4 by decide)
  have h₃ := Nat.pow_le_pow_right (by omega : 0 < b) (show 2 ≤ 4 by decide)
  have h₄ := Nat.pow_le_pow_right (by omega : 0 < b) (show 3 ≤ 4 by decide)
  apply le_trans _ ((Scale.poly hb).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold optionBits
  nlinarith [Nat.mul_le_mul_left b hk]

theorem paid (hb : 512 ≤ b) (hk : Fintype.card ι ≤ b^2) (hj : J.card ≤ b/8) :
    Fintype.card (Options J (Vert b)) * Real.exp (-(2:ℝ)^(b/2)) ≤ (1/2:ℝ)^(8*b) := by
  let k := Fintype.card ι
  have hh : (Fintype.card (Options J (Vert b)):ℝ) ≤ 2 ^ optionBits b k := by
    exact_mod_cast options (show J.card ≤ b by omega)
  rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_right_comm]
  have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hs : (↑(optionBits b k + 8*b):ℝ) ≤ 2^(b/2) := by exact_mod_cast afford hb hk
  calc
    _ ≤ (2:ℝ) ^ optionBits b k * 2^(8*b) * Real.exp (-(2:ℝ)^(b/2)) := by gcongr
    _ ≤ Real.exp (2^(b/2)) * Real.exp (-(2:ℝ)^(b/2)) := by
      rw [← pow_add]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      refine (pow_le_pow_left₀ (by norm_num) ht _).trans ?_
      rw [← Real.exp_nat_mul,mul_one]
      exact Real.exp_le_exp.mpr hs
    _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

def bad (z : Vert b) (p : Pair J (Vert b)) := ¬uniform p.1 z p.2

def window (z : Vert b) (u : Options J (Vert b)) (p : Pair J (Vert b)) :=
  misses u.1 (shift (change z u.2.1 u.2.2) p)

theorem fixed (hb : 512 ≤ b) (hk : Fintype.card ι ≤ b^2) (hj : J.card ≤ b/8)
    (z : Vert b) (u : Options J (Vert b)) :
    (𝔼 p, flag (window z u p)) ≤ Real.exp (-(2:ℝ)^(b/2)) := by
  refine le_trans (le_of_eq ?_) (one_bound hb hk hj u.1)
  exact Fintype.expect_equiv (shift (change z u.2.1 u.2.2)) _ _ fun _ => rfl

theorem combine (hb : 512 ≤ b) (hk : Fintype.card ι ≤ b^2) (hj : J.card+1 = b/8)
    (z : Vert b) :
    (𝔼 p : Pair J (Vert b), flag (bad z p)) ≤ (1/2:ℝ)^(8*b) := by
  have hs : J.card ≤ b/8 := by omega
  have hne : J.Nonempty := card_pos.mp (by omega)
  exact (flag_union_bound (bad z) (window z) (fun p => witness hne p z)
    (fixed hb hk hs z)).trans (paid hb hk hs)

theorem all_bound (hb : 512 ≤ b) (hk : Fintype.card ι ≤ b^2) (hj : J.card+1 = b/8)
    (z : Vert b) :
    (𝔼 g, flag (¬uniform g z (colors g J z))) ≤ (1/2:ℝ)^(8*b) := by
  rw [exchange]
  refine le_trans (le_of_eq ?_) (combine hb hk hj z)
  rw [← expect_product',univ_product_univ]
  rfl

end Ramsey.Implant
