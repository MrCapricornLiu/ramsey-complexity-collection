module
public import Ramsey.Implant.Optimum

/-! # Index the mandatory edits without orienting the ambient graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g h : RG m} {A : Finset (Vert b)}


abbrev Address (J : Finset (Positions m)) (b : ℕ) := UpperPairs ↥J ⊕ (↥J × Vert b)

def pair (P : Positions m → Vert b → Vert m) (i : Positions m)
    (z : Vert b) : Address J b → Vert m × Vert m
  | .inl q => (P q.val.1 z, P q.val.2 z)
  | .inr q => (P q.1 z, P i q.2)

def bills (P : Positions m → Vert b → Vert m) (i : Positions m)
    (J : Finset (Positions m)) (z : Vert b) (g : RG m) (A : Finset (Vert b))
    (f : Vert b → ↥J) : Finset (Address J b) :=
  (missing P J z g).disjSum (additions P i J z g A ∪
    (deletions P i J z g A).image (fun x => (f x,x)))

theorem bills_card (f : Vert b → ↥J) :
    (bills P i J z g A f).card = price P i J z g A := by
  have hd : Disjoint (additions P i J z g A)
      ((deletions P i J z g A).image (fun x => (f x,x))) := by
    rw [disjoint_left]
    intro q h₁ h₂
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₂
    exact (mem_filter.mp hx).2.1 (mem_filter.mp h₁).2.1
  rw [bills,card_disjSum,card_union_of_disjoint hd,
    card_image_of_injective _ (fun x y he => congrArg Prod.snd he),price,add_assoc]

theorem labels_eq (hp : Injective (uncurry P)) {j k x y} :
    P j x = P k y ↔ j = k ∧ x = y :=
  ⟨fun he => Prod.mk.inj (show (j,x) = (k,y) from hp he),
    fun ⟨h,h'⟩ => h ▸ h' ▸ rfl⟩

theorem pair_inj (hp : Injective (uncurry P)) (hi : i ∉ J) :
    Injective (pair (J:=J) P i z) := by
  rintro (q|q) (v|v) he <;> simp only [pair,Prod.mk.injEq,labels_eq hp] at he
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Subtype.ext he.1.1) (Subtype.ext he.2.1)))
  · exact False.elim (hi (he.2.1 ▸ q.val.2.property))
  · exact False.elim (hi (he.2.1 ▸ v.val.2.property))
  · exact congrArg Sum.inr (Prod.ext (Subtype.ext he.1.1) he.2.2)

theorem forward (hp : Injective (uncurry P)) (hi : i ∉ J) (q v : Address J b) :
    pair P i z q ≠ (pair P i z v).swap := by
  intro he
  rcases q with q|q <;> rcases v with v|v <;>
    simp only [pair,Prod.swap_prod_mk,Prod.mk.injEq,labels_eq hp] at he
  · have hl := q.property
    rw [show q.val.1 = v.val.2 from Subtype.ext he.1.1,
        show q.val.2 = v.val.1 from Subtype.ext he.2.1] at hl
    exact lt_asymm hl v.property
  · exact hi (he.1.1 ▸ q.val.1.property)
  · exact hi (he.2.1 ▸ v.val.1.property)
  · exact hi (he.1.1 ▸ q.1.property)

theorem cap :
    price P i J z g A ≤ J.card.choose 2 + J.card*A.card +
      (univ.filter (common P i J z g)).card := by
  apply Nat.add_le_add (Nat.add_le_add _ _)
  · exact card_le_card (fun _ hx => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hx).2.2⟩)
  · unfold missing
    refine (card_filter_le _ _).trans ?_
    rw [card_univ,Fintype.card_subtype,Fintype.card_product_filter_lt,Fintype.card_coe]
  · have hsub : additions P i J z g A ⊆ univ ×ˢ A := fun _ hx =>
      mem_product.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
    simpa using card_le_card hsub

end Ramsey.Implant
