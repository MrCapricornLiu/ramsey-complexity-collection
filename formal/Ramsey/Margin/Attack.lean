module
public import Ramsey.Margin.Disturb
public import Ramsey.Scale.Lower

/-! # An attack for every target, including all determining sets -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
set_option synthInstance.maxSize 1024
open Ramsey.Scale (extension_tail exposure scale fill fill_inj outer inner blocked obstruction)


theorem attack_solution : AttackGoal := by
  intro m a b u hb hm hu hu' e p hp i J hi hj z P
  have hP : Injective (uncurry P) := embed_inj e p hp
  let q := fun j : Fin J.card => (J.equivFin.symm j).val
  have hq : Injective q := Subtype.val_injective.comp J.equivFin.symm.injective
  have hqi (j) : q j ≠ i := fun he => hi (he ▸ (J.equivFin.symm j).property)
  let y : Vert b := fun l => !(z l)
  have hy : y ≠ z := by
    intro he
    let l : Fin b := ⟨0,by omega⟩
    have ht : (!(z l)) = z l := congrFun he l
    cases h : z l <;> simp [h] at ht
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq
    (show b/32 ≤ (univ : Finset (Fin b)).card by simp; omega)
  let w := fun j => P (q j) y
  let v := fun x => P i (fill T x)
  have hw : Injective w := fun _ _ he => hq ((labels_eq hP).mp he).1
  have hv : Injective v := fun _ _ he => fill_inj T ((labels_eq hP).mp he).2
  have hw₁ (j k) : w j ≠ P k z := fun he => hy ((labels_eq hP).mp he).2
  have hw₂ (j x) : w j ≠ P i x := fun he => hqi _ ((labels_eq hP).mp he).1
  have hv₁ (x k) (hk : k ∈ J) : v x ≠ P k z := fun he =>
    hi (((labels_eq hP).mp he).1.symm ▸ hk)
  have hd (j x) : w j ≠ v x := hw₂ j _
  have hcard : Fintype.card {j // j ∉ T} = b - b/32 := by simp [hT]
  have hμ : (Fintype.card ({j // j ∉ T} → Bool):ℝ)*(1/2:ℝ)^J.card = 2*scale b := by
    rw [Fintype.card_fun,hcard,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact exposure (by omega) hj
  have ht := extension_tail w hw v hv hd hu hu' _ hμ
  refine le_trans ?_ (add_le_add (small hb hm) ht)
  rw [←expect_add_distrib]
  apply expect_le_expect
  intro g _
  by_cases hg : RamseyBad (Fin (23*b)) g
  · simp only [flag,hg,↓reduceIte]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad _ _) = 0 from ite_eq_right hg,zero_add]
  refine flag_mono fun hn => ?_
  by_contra! hc
  apply hn
  intro A
  have hne : J.Nonempty := card_pos.mp (by omega)
  obtain ⟨h,h₁,h₂⟩ := (price_solution m b P hP i J hi hne z g A).1.1
  obtain ⟨l,hl,hc',hr,hb'⟩ := disturb hP hm hi hj ⟨0,by omega⟩ w hw v hv hd hw₁ hw₂
    hv₁ hg (show optimal P i J z g h A from ⟨h₁,h₂⟩)
  refine ⟨l,hl,?_,hr,?_⟩
  · obtain ⟨D,hd,hD⟩ := hc'
    exact ⟨D,hd.trans (by rw [←add_assoc]; exact add_le_add_right hc _),hD⟩
  have hb₀ : blocked (outer q y) (inner i T) (induced P l) :=
    ⟨⟨fun _ _ he => hq (congrArg Prod.fst he),hb'.1.2⟩,hb'.2⟩
  intro F _ hF
  change ∀ S : Finset (Positions m), S.card ≤ b/8 →
    Regular (rm F (b/32)) (Scale.full (induced P l)) S at hF
  exact obstruction (k:=3*m) (t:=J.card) (b:=b) (p:=q) (i:=i)
    hq hqi hj.le T hT.le y (induced P l) hb₀ F hF

end Ramsey.Margin
