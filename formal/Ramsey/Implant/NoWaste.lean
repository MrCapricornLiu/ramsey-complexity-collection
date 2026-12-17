module
public import Ramsey.Implant.Forced
public import Ramsey.Implant.Replace

/-! # All optimal edits preserve the ordinary edges and the required color classes -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g h : RG m} {A : Finset (Vert b)}


def optimal (P : Positions m → Vert b → Vert m) (i : Positions m)
    (J : Finset (Positions m)) (z : Vert b) (g h : RG m) (A : Finset (Vert b)) :=
  requested P i J z h A ∧ edgeCost g h (price P i J z g A)

theorem optimal.locality (ho : optimal P i J z g h A)
    (hp : Injective (uncurry P)) (hi : i ∉ J) (hne : J.Nonempty)
    (x y : Vert m) (he : edge g x y ≠ edge h x y) :
    CanEdit P i J z x y := by
  obtain ⟨_,hf⟩ := (forced hp hi hne ho.1 ho.2).2 le_rfl
  obtain ⟨q,_,heq⟩ := hf _ _ he
  have aux (r : Address J b) : CanEdit P i J z (pair P i z r).1 (pair P i z r).2 := by
    rcases r with r|r
    · exact .inl ⟨⟨_,r.val.1.2,rfl⟩,.inl ⟨_,r.val.2.2,rfl⟩⟩
    exact .inl ⟨⟨_,r.1.2,rfl⟩,.inr ⟨r.2,rfl⟩⟩
  have ha := aux q
  rcases heq with ha'|ha' <;> rw [ha'] at ha
  · exact ha
  · exact or_comm.mp ha

theorem optimal.same (ho : optimal P i J z g h A)
    (hp : Injective (uncurry P)) (hi : i ∉ J) (hne : J.Nonempty) :
    Implant.same (induced P g) (induced P h) J z := by
  intro j x l y hx hy
  by_contra he
  rcases ho.locality hp hi hne (P j x) (P l y) he with ⟨⟨u,hu,ht⟩,_⟩|⟨⟨u,hu,ht⟩,_⟩
  · obtain ⟨rfl,rfl⟩ := (labels_eq hp).mp ht
    exact hx ⟨hu,rfl⟩
  obtain ⟨rfl,rfl⟩ := (labels_eq hp).mp ht
  exact hy ⟨hu,rfl⟩

theorem optimal.loss (ho : optimal P i J z g h A)
    (hp : Injective (uncurry P)) (hi : i ∉ J) (hne : J.Nonempty)
    {j l : Positions m} {x : Vert b} (hx : ordinary J z j x)
    (h₁ : edge g (P l z) (P j x) = true) (h₂ : edge h (P l z) (P j x) ≠ true) :
    j = i ∧ common P i J z g x := by
  obtain ⟨f,hf⟩ := (forced hp hi hne ho.1 ho.2).2 le_rfl
  obtain ⟨q,hq,he⟩ := hf (P l z) (P j x) (by rw [h₁]; exact h₂.symm)
  have hv : edge g (pair P i z q).1 (pair P i z q).2 = true := by
    rcases he with h'|h' <;> rw [h']
    · exact h₁
    · exact (symmetric _ _ _).trans h₁
  rcases q with q|q
  · have ht := (mem_filter.mp (inl_mem_disjSum.mp hq)).2
    simp only [pair,ht] at hv
    contradiction
  rcases mem_union.mp (inr_mem_disjSum.mp hq) with h'|h'
  · have ht := (mem_filter.mp h').2.2
    simp only [pair,ht] at hv
    contradiction
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
  rcases he with he|he
  · obtain ⟨he',rfl⟩ := (labels_eq hp).mp (congrArg Prod.snd he)
    exact ⟨he'.symm,(mem_filter.mp hu).2.2⟩
  have ht : P (f u) z = P j x := congrArg Prod.fst he
  obtain ⟨h₃,h₄⟩ := (labels_eq hp).mp ht
  exact False.elim (hx ⟨h₃ ▸ (f u).property,h₄.symm⟩)

theorem optimal.pattern (ho : optimal P i J z g h A)
    (hp : Injective (uncurry P)) (hi : i ∉ J) (hne : J.Nonempty)
    (V : Finset (Positions m)) (hv : V ⊆ J) (j : Positions m) (x : Vert b)
    (hx : ordinary J z j x) (he : V ≠ J ∨ j ≠ i)
    (hc : colors (induced P g) J z j x = code J V) : links (induced P h) V z j x := by
  have hc' (l) (hl : l ∈ J) : edge g (P l z) (P j x) = true ↔ l ∈ V := by
    have ht : colors (induced P g) J z j x ⟨l,hl⟩ = true ↔ l ∈ V := by
      rw [hc]
      simp [code]
    exact ht
  intro l hl
  by_contra hbad
  obtain ⟨rfl,hall⟩ := ho.loss hp hi hne hx ((hc' _ (hv hl)).mpr hl) hbad
  exact (he.resolve_right (not_not.mpr rfl))
    (Subset.antisymm hv (fun u hu => (hc' u hu).mp (hall _ hu)))

end Ramsey.Implant
