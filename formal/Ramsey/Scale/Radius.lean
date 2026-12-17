module
public import Ramsey.Scale.Upper

/-! # Adversarial cross-edge changes, with both their locations and the field chosen last -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024
variable {b k n : ℕ}
open Ramsey.Simultaneous (Pass)


def flips (ed : Fin n → Option (Place b k)) :
    Equiv.Perm (Sample (Fin k) (Vert b) Unit) := by
  apply Involutive.toPerm (changed ed)
  intro a
  funext i x
  refine Prod.ext (Subsingleton.elim _ _) ?_
  funext j y
  have h (z t : Bool) : xor (xor z t) t = z := by cases z <;> cases t <;> rfl
  exact h _ _

theorem options (hb : 512 ≤ b) (hk : k ≤ b^2) :
    Fintype.card (Option (Place b k)) ≤ 2^(8*b) := by
  have h : k ≤ 2^b := by
    refine hk.trans ((le_trans ?_ (poly hb)).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have h := Nat.pow_le_pow_right (by omega : 0 < b) (show 2 ≤ 4 by decide)
    omega
  simp only [Place,Fintype.card_option,Fintype.card_prod,Vert,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]
  calc
    _ ≤ (2^b * 2^b) * (2^b * 2^b) + 1 := by gcongr
    _ ≤ 2^(b+b+(b+b)+1) := by
      rw [pow_succ,mul_two,pow_add,pow_add]
      exact Nat.add_le_add (le_refl _) (Nat.succ_le_of_lt (by positivity))
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem radius_size (hb : 512 ≤ b) (hk : k ≤ b^2)
    (hn : 256*b*(b+1)*n ≤ scale b) :
    (Fintype.card (Fin n → Option (Place b k)):ℝ) ≤ Real.exp (exponent b / 2) := by
  have h₁ : Fintype.card (Fin n → Option (Place b k)) ≤ 2^(8*b*n) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (options hb hk) _
  have h₂ : (↑(8*b*n):ℝ) ≤ exponent b / 2 := by
    unfold exponent
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ (by positivity)]
    have h : (256:ℝ)*b*(b+1)*n ≤ scale b := by exact_mod_cast hn
    push_cast
    linarith
  have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply (show (Fintype.card (Fin n → Option (Place b k)):ℝ) ≤ 2^(8*b*n) by
    exact_mod_cast h₁).trans
  refine le_trans (pow_le_pow_left₀ (by norm_num) ht _) ?_
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.exp_le_exp.mpr h₂

theorem radius_solution : RadiusGoal := by
  intro b k n hb hk hn
  have ht := BinaryRamsey.transformed_bound (fun a : Sample (Fin k) (Vert b) Unit =>
    ¬ Pass (sampled (alwaysOn _) a)) (flips (n:=n))
    (upper_solution (Fin k) (Fin b) (by simpa) (by simpa))
  simp only [Fintype.card_fin] at ht
  apply ht.trans
  refine (mul_le_mul_of_nonneg_right (radius_size hb hk hn) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end Ramsey.Scale
