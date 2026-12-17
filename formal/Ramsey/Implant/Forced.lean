module
public import Ramsey.Implant.Payments

/-! # Any cover must pay for each required edge, with equality forcing its support -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g h : RG m} {A : Finset (Vert b)}


theorem mandatory (hne : J.Nonempty) (hh : requested P i J z h A) :
    ∃ f : Vert b → ↥J, ∀ q ∈ bills P i J z g A f,
      edge g (pair P i z q).1 (pair P i z q).2 ≠ edge h (pair P i z q).1 (pair P i z q).2 := by
  have aux (x : Vert b) : ∃ j : ↥J, x ∉ A → edge h (P j z) (P i x) ≠ true := by
    by_cases hx : x ∈ A
    · obtain ⟨j,hj⟩ := hne
      exact ⟨⟨j,hj⟩,fun h' => (h' hx).elim⟩
    have ht : ¬common P i J z h x := mt (hh.2 x).mp hx
    unfold common at ht
    push Not at ht
    obtain ⟨j,hj,h⟩ := ht
    exact ⟨⟨j,hj⟩,fun _ => by simp [h]⟩
  choose f hf using aux
  refine ⟨f,?_⟩
  rintro (q|q) hq
  · have he := (mem_filter.mp (inl_mem_disjSum.mp hq)).2
    have ha := hh.1.2 _ _ q.property.ne
    simpa only [pair,he,ha] using Bool.false_ne_true
  have he := mem_union.mp (inr_mem_disjSum.mp hq)
  rcases he with he|he
  · obtain ⟨hx,hy⟩ := (mem_filter.mp he).2
    have hc := (hh.2 _).mpr hx _ q.1.property
    simpa only [pair,hy,hc] using Bool.false_ne_true
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨hx',ht⟩ := (mem_filter.mp hx).2
  simp only [pair,ht _ (f x).property]
  exact (hf x hx').symm

/-- Reorient each obligation into an arbitrary list covering the changes. -/
theorem forced (hp : Injective (uncurry P)) (hi : i ∉ J) (hne : J.Nonempty)
    (hh : requested P i J z h A) {n : ℕ} (hc : edgeCost g h n) :
    price P i J z g A ≤ n ∧
    (n ≤ price P i J z g A →
      ∃ f : Vert b → ↥J, ∀ x y, edge g x y ≠ edge h x y →
        ∃ q ∈ bills P i J z g A f, pair P i z q = (x,y) ∨ pair P i z q = (y,x)) := by
  obtain ⟨D,hd,hs⟩ := hc
  have hdn : D.card ≤ n := by exact_mod_cast hd
  obtain ⟨f,hf⟩ := mandatory (g:=g) hne hh
  let Q := bills P i J z g A f
  let u := pair (J:=J) P i z
  let v := fun q => if u q ∈ D then u q else (u q).swap
  have hsub : Q.image v ⊆ D := by
    intro p h'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    have he : u q ∈ D ∨ (u q).swap ∈ D := hs _ _ (hf q hq)
    unfold v
    split <;> tauto
  have hinj : Injective v := by
    intro q q' he
    dsimp only [v] at he
    split_ifs at he
    · exact pair_inj hp hi he
    · exact False.elim (forward hp hi q q' he)
    · exact False.elim (forward hp hi q' q he.symm)
    · exact pair_inj hp hi (Prod.swap_injective he)
  have hcard : (Q.image v).card = price P i J z g A :=
    (card_image_of_injective _ hinj).trans (bills_card f)
  refine ⟨(hcard.ge.trans (card_le_card hsub)).trans hdn,?_⟩
  intro hn
  have heq := eq_of_subset_of_card_le hsub (hdn.trans (hn.trans hcard.ge))
  refine ⟨f,?_⟩
  have aux (x y : Vert m) (ht : (x,y) ∈ D) :
      ∃ q ∈ Q, u q = (x,y) ∨ u q = (y,x) := by
    rw [← heq] at ht
    obtain ⟨q,hq,hv⟩ := mem_image.mp ht
    refine ⟨q,hq,?_⟩
    dsimp only [v] at hv
    split at hv
    · exact Or.inl hv
    · exact Or.inr (by simpa using congrArg Prod.swap hv)
  intro x y hxy
  rcases hs x y hxy with he|he
  · exact aux x y he
  obtain ⟨q,hq,ht⟩ := aux y x he
  exact ⟨q,hq,ht.symm⟩

end Ramsey.Implant
