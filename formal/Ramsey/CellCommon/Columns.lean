module
public import Ramsey.CellDag.Tail

/-! # Uniform binary words and bounded differences -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellCommon
open BinaryRamsey CellDag

variable {Y X : Type} [Fintype Y] [Fintype X]

/-- Keep the rows whose word is constantly c. -/
def constantRows (c : Bool) (a : Y × X → Bool) : Finset Y :=
  univ.filter fun y => (fun x => a (y,x)) = (fun _ => c)

def count (c : Bool) (a : Y × X → Bool) : ℝ := (constantRows c a).card

theorem mem_constantRows {c : Bool} {a : Y × X → Bool} {y : Y} :
    y ∈ constantRows c a ↔ ∀ x : X, a (y,x) = c := by
  simp [constantRows,funext_iff]

theorem count_sum (c : Bool) (a : Y × X → Bool) :
    count c a = ∑ y : Y, if (fun x => a (y,x)) = (fun _ => c) then (1:ℝ) else 0 := by
  rw [count,constantRows,card_filter]
  push_cast
  rfl

section Averages

variable [DecidableEq Y] [DecidableEq X]

theorem one_word (c : Bool) (y : Y) :
    (𝔼 a : Y × X → Bool, if (fun x => a (y,x)) = (fun _ => c) then (1:ℝ) else 0)
      = 1 / 2 ^ Fintype.card X := by
  let e := (Equiv.curry Y X Bool).trans (Equiv.piSplitAt y (fun _ => X → Bool))
  let f := fun w : X → Bool => if w = (fun _ => c) then (1:ℝ) else 0
  trans 𝔼 p : (X → Bool) × ({j : Y // j ≠ y} → X → Bool), f p.1
  · exact Fintype.expect_equiv e _ _ (fun _ => rfl)
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]
  rw [expect_eq_sum_div_card]
  simp [f]

theorem count_mean (c : Bool) :
    (𝔼 a : Y × X → Bool, count c a) = (Fintype.card Y : ℝ) / 2 ^ Fintype.card X := by
  simp_rw [count_sum]
  rw [expect_sum_comm]
  simp_rw [one_word]
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

end Averages

theorem count_uses (c : Bool) : Uses (univ : Finset (Y × X)) (count c) := by
  intro a b h
  rw [show a = b from funext fun i => h i (mem_univ i)]

/-- Flipping one bit only changes the row containing that bit. -/
theorem count_changes (c : Bool) : Changes (count (Y:=Y) (X:=X) c) := by
  rintro ⟨y,x⟩ a
  rw [count_sum,count_sum,← sum_sub_distrib,sum_eq_single y]
  · split_ifs <;> norm_num
  · intro j _ hj
    have he : (fun z => toggle (y,x) a (j,z)) = (fun z => a (j,z)) := by
      funext z
      simp [toggle_apply,hj]
    rw [he,sub_self]
  · simp

end Ramsey.CellCommon
