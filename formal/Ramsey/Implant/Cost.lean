module
public import Ramsey.Implant.Charge
public import Ramsey.Implant.Solution

/-! # Finite simultaneous cost bound for all neighbourhood requests -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
open Ramsey.Scale (avoids extenders extension_tail)


theorem cost_solution : CostGoal := by
  intro m a b u hb hm hu hu' e p hp i J hi hj z μ
  let P := embedLabel e p
  have hP := embed_inj e p hp
  have hw : Injective (marked P J z) := by
    intro v w he
    have h' : ((J.equivFin.symm v).val,z) = ((J.equivFin.symm w).val,z) := hP he
    exact J.equivFin.symm.injective (Subtype.ext (congrArg Prod.fst h'))
  have hv : Injective (P i) := fun x y he => congrArg Prod.snd
    (show (i,x) = (i,y) from hP he)
  have hd (j x) : marked P J z j ≠ P i x := by
    intro he
    have h' : ((J.equivFin.symm j).val,z) = (i,x) := hP he
    exact hi ((show (J.equivFin.symm j).val = i from congrArg Prod.fst h') ▸
      (J.equivFin.symm j).property)
  have ht := extension_tail (marked P J z) hw (P i) hv hd hu hu' μ (by simp [μ])
  have h₁ := small hb hm
  have hk : Fintype.card (Positions m) ≤ b^2 := by
    simp only [Positions,Fintype.card_fin,hm]; nlinarith
  have h₂ : (𝔼 g : RG m, flag (¬uniform (induced (embedLabel e p) g) z
      (colors (induced (embedLabel e p) g) J z))) ≤ (1/2:ℝ)^m := by
    refine le_trans (le_of_eq ?_) ((all_bound (by omega) hk hj z).trans (le_of_eq ?_))
    · exact expect_restrictGraph _ (embed_inj e p hp) (fun w => flag (¬uniform w z (colors w J z)))
    · rw [← hm]
  rw [two_mul]
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) ht)
  rw [←expect_add_distrib,←expect_add_distrib]
  apply expect_le_expect
  intro g _
  by_cases hg : RamseyBad (Fin (23*b)) g
  · simp only [flag,hg,↓reduceIte]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad _ _) = 0 from ite_eq_right hg,zero_add]
  by_cases hr : uniform (induced P g) z (colors (induced P g) J z)
  case neg =>
    rw [show flag (¬ uniform _ _ _) = 1 from ite_eq_left hr]
    unfold flag
    split_ifs <;> norm_num
  rw [show flag (¬ uniform _ _ _) = 0 from ite_eq_right (not_not.mpr hr),zero_add]
  refine flag_mono fun hn => ?_
  by_contra! hc
  apply hn
  intro A
  obtain ⟨j,hj'⟩ := card_pos.mp (show 0 < J.card by omega)
  let h := replace P i j J z A g
  have hq : induced P h = edit A (induced P g) i j J z := replaced P i j J z A g hP
  have hs := allowed P i j J z A g
  refine ⟨h,hs,?_,preserved hm e p i J hj z hs hg,⟨?_,?_⟩,?_,?_⟩
  · obtain ⟨D,hc',hD⟩ := charge (z:=z) (g:=g) (P:=P) hP hi j A
    exact ⟨D,hc'.trans (add_le_add_right hc _),hD⟩
  · intro u v huv
    have he : (u.val,z) = (v.val,z) := hP huv
    exact Subtype.ext (congrArg Prod.fst he)
  · intro u v huv
    change edge (induced P h) (u,z) (v,z) = true
    rw [hq]
    exact edit_complete _ _ _ _ _ _ _ u.2 _ v.2 (fun he => huv (Subtype.ext he))
  · intro x
    change links (induced P h) J z i x ↔ x ∈ A
    rw [hq]
    exact edit_link _ _ hi hj' _ _
  · intro F _
    change Through (rm F (b/32)) (induced P h) (b/8) ↔ _
    rw [hq,← hj]
    have h' : ready (rm F (b/32)) (induced P g) z (colors (induced P g) J z) (J.card+1) := by
      rw [hj]
      exact hr F
    exact instantiated (A : Set (Vert b)) hi hj' h'

end Ramsey.Implant
