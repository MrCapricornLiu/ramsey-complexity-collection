module
public import Ramsey.Unary.Challenge
public import Ramsey.Unary.Exact
public import Ramsey.Unary.Operand
public import Ramsey.Unary.Mask

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.Unary

theorem link_theorem : LinkGoal := by
  intro ι V F _ _ _ _ R A S J i sym hi hj he
  have hs := Finset.card_erase_add_one hi
  exact detect_of_exact sym hj (exact_links sym he hj (by omega))

theorem hitting : HittingGoal := by
  intro ι V F _ _ _ _ R A q C B sym irr hq he hp
  exact hit_of_regular B irr hq (fun _ hs => regular_of_extend sym he hs) hp

theorem counting : CountingGoal := by
  intro ι V F _ _ _ _ R A q D C r sym irr hq many h0 h1 hp
  exact sample_bound many (fun B he => hitting ι V F R A q C B sym irr hq he hp) h0 h1

theorem hard_of_many {ι V : Type} [Fintype ι] [Fintype V] [Nonempty V]
    {R : V → V → Prop} {A : ι → V → Prop} {q D : ℕ} {r s : ℝ}
    (sym : ∀ x y, R x y → R y x) (irr : ∀ v, ¬ R v v) (hq : 2 ≤ q)
    (many : Many R A (2*q-2) D) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : s * r^q + loss (Fintype.card V) (Fintype.card ι) (2*q-2) ((1-r)^D) ≤ 1) :
    Hard R A q s := by
  intro F _ C hp
  have h := counting ι V F R A q D C r sym irr hq many hr.le hr1 hp
  exact le_of_mul_le_mul_right (le_of_add_le_add_right (hs.trans h)) (pow_pos hr _)

end Ramsey.Unary
