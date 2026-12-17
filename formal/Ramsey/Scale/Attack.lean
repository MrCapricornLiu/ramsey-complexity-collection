module
public import Ramsey.Scale.Encode
public import Ramsey.Scale.Destroy
public import Ramsey.Scale.Lower

/-! # An adaptive attack with a matching exponential scale -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024

theorem attack_solution : AttackGoal := by
  intro b k n u hb hk hu hu' hn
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
  have hcard : Fintype.card {j // j ∉ A} = b - b/32 := by
    simp [ha]
  have hμ : (Fintype.card ({j // j ∉ A} → Bool):ℝ)*(1/2:ℝ)^t = 2*scale b := by
    rw [Fintype.card_fun,hcard,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact exposure hb ht
  have ht' := extension_tail (outer p z) hw (inner i A) hv hd hu hu' _ hμ
  let E := fun a => ¬∃ ed : Fin n → Option (Place b k),
    Fails (sampled (alwaysOn (Fin k)) (changed ed a))
  rw [← expect_restrictRows (@Prod.mk (Fin k) (Vert b)) (fun _ _ h => h)
    (fun a => flag (E a))]
  apply le_trans _ ht'
  refine expect_le_expect fun g _ => flag_mono fun h => ?_
  by_contra! hlow
  obtain ⟨g',D,hc,hs,hg'⟩ := destroy (outer p z) hw ⟨0,by omega⟩ (inner i A) hv hd g
  have hm : t^2 + (extenders (outer p z) (inner i A) g).card ≤ n := by
    have hh := (add_le_add_right hlow ((t:ℝ)^2)).trans hn
    exact_mod_cast hh
  obtain ⟨ed,he⟩ := encode g g' D (hc.trans hm) hs
  apply h
  refine ⟨ed,?_⟩
  rw [he]
  exact obstruction hp hi ht.le A ha.le z g' hg'

end Ramsey.Scale
