module
public import Ramsey.Margin.Class

/-! # One event for all admissible patterns and enlargements -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
set_option synthInstance.maxSize 1024
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ} {J : Finset ι}


theorem paid (hb : 512 ≤ b) (hk : Fintype.card ι ≤ b^2) (hj : J.card ≤ b/8) :
    Fintype.card (Options J (Vert b)) * Real.exp (-(Scale.exponent b / 2)) ≤
      Real.exp (-(Scale.exponent b / 4)) := by
  let k := Fintype.card ι
  have hh : (Fintype.card (Options J (Vert b)):ℝ) ≤ 2 ^ optionBits b k := by
    exact_mod_cast options (show J.card ≤ b by omega)
  have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hs : (↑(optionBits b k):ℝ) ≤ 2^(b/2) := by
    exact_mod_cast (Nat.le_add_right _ _).trans (afford hb hk)
  have hu := hh.trans (pow_le_pow_left₀ (by norm_num) ht _)
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,mul_one,← Real.exp_add,Real.exp_le_exp]
  linarith [sufficient hb]

def bad (z : Vert b) (p : Pair J (Vert b)) := ¬uniform p.1 z p.2

def window (z : Vert b) (u : Options J (Vert b)) (p : Pair J (Vert b)) :=
  misses u.1 (shift (change z u.2.1 u.2.2) p)

theorem fixed (hb : 512 ≤ b) (hk : Fintype.card ι ≤ b^2) (hj : J.card+1 = b/8)
    (z : Vert b) (u : Options J (Vert b)) :
    (𝔼 p, flag (window z u p)) ≤ Real.exp (-(Scale.exponent b / 2)) := by
  refine le_trans (le_of_eq ?_) (one_bound hb hk hj u.1)
  exact Fintype.expect_equiv (shift (change z u.2.1 u.2.2)) _ _ fun _ => rfl

theorem combine (hb : 512 ≤ b) (hk : Fintype.card ι ≤ b^2) (hj : J.card+1 = b/8)
    (z : Vert b) :
    (𝔼 p : Pair J (Vert b), flag (bad z p)) ≤ Real.exp (-(Scale.exponent b / 4)) := by
  have hs : J.card ≤ b/8 := by omega
  have hne : J.Nonempty := card_pos.mp (by omega)
  exact (flag_union_bound (bad z) (window z) (fun p => witness hne p z)
    (fixed hb hk hj z)).trans (paid hb hk hs)

theorem all_bound (hb : 512 ≤ b) (hk : Fintype.card ι ≤ b^2) (hj : J.card+1 = b/8)
    (z : Vert b) :
    (𝔼 g, flag (¬uniform g z (colors g J z))) ≤ Real.exp (-(Scale.exponent b / 4)) := by
  rw [exchange]
  refine le_trans (le_of_eq ?_) (combine hb hk hj z)
  rw [← expect_product',univ_product_univ]
  rfl

end Ramsey.Margin
