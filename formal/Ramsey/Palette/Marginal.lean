module
public import Ramsey.Palette.ColourProject

@[expose] public section
/-! # Consistent local linear forms for the constant code -/

noncomputable section
open Function Equiv Finset
namespace Ramsey.Palette

variable {ι C F : Type} [DecidableEq ι] [Field F]
variable {S T : Finset ι} {f : Arr ι C F}

def supported (S : Finset ι) (f : Arr ι C F) : Prop :=
  ∀ x y : ι → C, (∀ j ∈ S, x j = y j) → f x = f y

theorem supported.box (hf : supported S f) : f ∈ boxSpace (plain C F) S := by
  apply mem_box.mpr
  intro j hj x u v
  apply hf
  intro k hk
  have hn : k ≠ j := fun he => hj (he ▸ hk)
  rw [update_of_ne hn,update_of_ne hn]

variable [Fintype ι]

theorem supported_of_box (hf : f ∈ boxSpace (plain C F) S) : supported S f := by
  intro x y h
  have aux (T : Finset ι) : f (T.piecewise x y) = f y := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [piecewise_insert]
      by_cases h' : j ∈ S
      · rw [h j h', ← T.piecewise_eq_of_notMem x y hj, update_eq_self]
        exact ih
      have he := (mem_box.mp hf j h') (T.piecewise x y) (x j) (T.piecewise x y j)
      simp only [update_eq_self] at he
      exact he.trans ih
  simpa using aux univ

omit [Fintype ι] in
/-- Linear forms on all small coordinate sets glue whenever they agree
on intersections. Extend by correcting one set at a time. -/
theorem glue_forms (A : Finset (Finset ι)) (y : ι → C)
    (L : Finset ι → (Arr ι C F →ₗ[F] F))
    (hL : ∀ S ∈ A, ∀ T ∈ A, ∀ f, supported (S ∩ T) f → L S f = L T f) :
    ∃ P : Arr ι C F →ₗ[F] F, ∀ S ∈ A, ∀ f, supported S f → P f = L S f := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert S A _ ih =>
    obtain ⟨P,hP⟩ := ih (fun U hu T ht => hL U (mem_insert_of_mem hu) T (mem_insert_of_mem ht))
    let proj : Arr ι C F →ₗ[F] Arr ι C F := LinearMap.funLeft F F (fun x => S.piecewise x y)
    refine ⟨P + (L S - P).comp proj, ?_⟩
    intro T ht f hf
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply]
    rcases mem_insert.mp ht with rfl | ht
    · have he : proj f = f := by
        funext x
        exact hf _ _ (fun j hj => T.piecewise_eq_of_mem x y hj)
      rw [he]
      abel
    have hi : supported (S ∩ T) (proj f) := by
      intro x z hh
      apply hf
      intro j hj
      change S.piecewise x y j = S.piecewise z y j
      by_cases h : j ∈ S
      · rw [piecewise_eq_of_mem _ _ _ h,piecewise_eq_of_mem _ _ _ h,hh j (mem_inter.mpr ⟨h,hj⟩)]
      rw [piecewise_eq_of_notMem _ _ _ h,piecewise_eq_of_notMem _ _ _ h]
    have hi' : supported T (proj f) :=
      fun x z h => hi x z (fun _ hj => h _ (mem_inter.mp hj).2)
    rw [hP T ht f hf,hP T ht _ hi',hL S (mem_insert_self _ _) T (mem_insert_of_mem ht) _ hi,
      sub_self,add_zero]

end Ramsey.Palette
