module
public import Ramsey.Implant.Slice

/-! # Enlarge each part arbitrarily if all one-label extensions pass -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

open Ramsey.Palette
variable {ι X F : Type} [DecidableEq ι] [Field F]
    {G H : Family ι X} {S T D : Finset ι} {i : ι} {U : Submodule F (X → F)}

def active (G : Family ι X) (P : ι → X → Prop) : Family ι X where
  K S x := G.K S x ∧ ∀ i ∈ S, P i (x i)
  empty _ := ⟨G.empty _,by simp⟩
  shrink h hx := ⟨G.shrink h hx.1,fun i hi => hx.2 i (h hi)⟩
  locality h hx := ⟨G.locality h hx.1,fun i hi => by rw [← h i hi]; exact hx.2 i hi⟩

theorem regular_at (he : ∀ T ⊆ S, ∀ x, G.K T x ↔ H.K T x) (h : Regular U G S) :
    Regular U H S := by
  intro i hi J hj
  have e₁ : H.K S = G.K S := funext fun x => propext (he _ (Subset.refl _) x).symm
  have e₂ : H.K (S.erase i) = G.K (S.erase i) :=
    funext fun x => propext (he _ (erase_subset _ _) x).symm
  unfold Detects
  rw [e₁,e₂]
  exact h i hi J hj

variable {P C : ι → X → Prop}

def add (C P : ι → X → Prop) (w : ι → Option X) (j : ι) (x : X) : Prop :=
  C j x ∨ (P j x ∧ w j = some x)

variable [Fintype X]

theorem expand (hc : ∀ j ∈ S, ∀ x, C j x → P j x)
    (h : ∀ w, Regular U (active G (add C P w)) S) :
    Regular U (active G P) S := by
  let M := fun (A : Finset ι) (w : ι → Option X) j x =>
    if j ∈ A then P j x else add C P w j x
  have all (A : Finset ι) (ha : A ⊆ S) (w) : Regular U (active G (M A w)) S := by
    induction A using Finset.induction_on generalizing w with
    | empty => simpa [M] using h w
    | @insert i A hi ih =>
      have ht : A ⊆ S := (subset_insert _ _).trans ha
      apply extend (i:=i) (ih ht (update w i none))
      · intro x hx
        refine ⟨hx.1, fun j hj => ?_⟩
        have hz := hx.2 j hj
        by_cases he : j = i
        · subst j
          simpa [M,add,hi] using hc i hj _ (by simpa [M,add,hi] using hz)
        · simpa [M,he,add] using hz
      · intro x hx
        refine ⟨hx.1, fun j hj => ?_⟩
        simpa [M,add,(mem_erase.mp hj).1] using hx.2 j hj
      · intro v
        refine ⟨active G (M A (update w i (some v))),S,⟨erase_subset _ _,?_,?_⟩,ih ht _⟩
        · intro x _ hx
          refine ⟨hx.1, fun j hj => ?_⟩
          have hz := hx.2 j hj
          by_cases he : j = i
          · subst j
            simp only [M,hi,↓reduceIte,add] at hz
            simpa [M] using hz.elim (hc i hj _) And.left
          · simpa [M,he,add] using hz
        · intro l _ x hv hx
          refine ⟨hx.1, fun j hj => ?_⟩
          have hz := hx.2 j hj
          by_cases he : j = i
          · subst j
            have hp : P i (x i) := by simpa [M] using hz
            simp [M,add,hi,hp,← hv]
          · simpa [M,he,add] using hz
  apply regular_at _ (all S (Subset.refl _) (fun _ => none))
  intro T ht x
  exact and_congr Iff.rfl (forall_congr' fun j =>
    forall_congr' fun hj => by simp [M,ht hj])

end Ramsey.Implant
