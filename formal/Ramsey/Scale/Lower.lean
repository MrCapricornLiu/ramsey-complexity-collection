module
public import Ramsey.Scale.Balance
public import Ramsey.Scale.Witness

/-! # A matching exponent up to a linear factor in the block length -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024


theorem lower_solution : LowerGoal := by
  intro b k hb hk
  let t := b/8 - 1
  have ht : t+1 = b/8 := by unfold t; omega
  let i : Fin k := ⟨t,by omega⟩
  let p : Fin t → Fin k := Fin.castLE (by omega)
  have hp : Injective p := Fin.castLE_injective _
  have hi (j) : p j ≠ i := fun he => j.isLt.ne (congrArg Fin.val he)
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show b/32 ≤ (univ : Finset (Fin b)).card by simp; omega)
  let z : Vert b := fun _ => true
  have hw : Injective (outer p z) := fun _ _ h => hp (congrArg Prod.fst h)
  have hv : Injective (inner i A) := fun _ _ h => fill_inj A (congrArg Prod.snd h)
  have hd (j a) : outer p z j ≠ inner i A a := fun h => hi j (congrArg Prod.fst h)
  have hm := blocked_mass (outer p z) hw (inner i A) hv hd
  have hcard : Fintype.card {j // j ∉ A} = b - b/32 := by
    simp [ha]
  rw [Fintype.card_fun,hcard,Fintype.card_bool] at hm
  rw [← expect_restrictRows (@Prod.mk (Fin k) (Vert b)) (fun _ _ h => h)
    (fun a => flag (Fails (sampled (alwaysOn (Fin k)) a)))]
  apply ((estimate hb ht).trans_eq hm.symm).trans
  exact expect_le_expect fun g _ => flag_mono (obstruction hp hi ht.le A ha.le z g)

end Ramsey.Scale
