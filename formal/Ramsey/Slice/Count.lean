module
public import Ramsey.Slice.Gadget

/-! # Counting homogeneous subsets in a disjoint sum of vertex sets -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Slice

variable {U V W : Type} {E : Rel (U ⊕ V)} {S : Finset (U ⊕ V)} {b : Bool}

theorem Hom.left (h : Hom E S b) :
    Hom (fun u v => E (.inl u) (.inl v)) S.toLeft b :=
  fun _ hu _ hv hn => h _ (mem_toLeft.mp hu) _ (mem_toLeft.mp hv) (Sum.inl_injective.ne hn)

theorem Hom.right (h : Hom E S b) :
    Hom (fun u v => E (.inr u) (.inr v)) S.toRight b :=
  fun _ hu _ hv hn => h _ (mem_toRight.mp hu) _ (mem_toRight.mp hv) (Sum.inr_injective.ne hn)

theorem Hom.cross (h : Hom E S true) {u : U} {v : V}
    (hu : u ∈ S.toLeft) (hv : v ∈ S.toRight) : E (.inl u) (.inr v) :=
  (h _ (mem_toLeft.mp hu) _ (mem_toRight.mp hv) (by simp)).mpr rfl

theorem Hom.positive {F : Rel W} {T : Finset W} (h : Hom F T true)
    {u v : W} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) : F u v := (h _ hu _ hv hne).mpr rfl

theorem Hom.negative {F : Rel W} {T : Finset W} (h : Hom F T false)
    {u v : W} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) : ¬F u v :=
  fun he => Bool.false_ne_true ((h _ hu _ hv hne).mp he)

theorem singles [Fintype W] {T : Finset U} {f : U → W}
    (hf : Set.InjOn f ↑T) : T.card ≤ Fintype.card W :=
  (card_image_of_injOn hf).symm.le.trans (card_le_univ _)

theorem doubles [Fintype W] {R : Finset U} {T : Finset V} {f : U → W} {g : V → W}
    (hf : Set.InjOn f ↑R) (hg : Set.InjOn g ↑T) (h : ∀ r ∈ R, ∀ t ∈ T, f r ≠ g t) :
    R.card + T.card ≤ Fintype.card W := by
  have hd : Disjoint (R.image f) (T.image g) := by
    refine disjoint_left.mpr ?_
    intro v hv hv'
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    obtain ⟨t,ht,he⟩ := mem_image.mp hv'
    exact h r hr t ht he.symm
  rw [← card_image_of_injOn hf,← card_image_of_injOn hg,← card_union_of_disjoint hd]
  exact card_le_univ _

end Ramsey.Slice
