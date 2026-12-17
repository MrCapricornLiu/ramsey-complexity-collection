module
public import Ramsey.CellTree.CellGoal

/-! # The rank of a finite family and its submodular inequality -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellBasis
open Parity CellTree

variable {I W F : Type} [Field F] [AddCommGroup W] [Module F W]

/-- The dimension of the span of the vectors indexed by A. -/
def dim (F : Type) [Field F] [Module F W] (v : I → W) (A : Finset I) : ℕ :=
  finrank F (Submodule.span F (v '' (A : Set I)))

theorem dim_eq {v : I → W} {A : Finset I}
    (hi : LinearIndependent F (fun i : A => v i)) : dim F v A = A.card := by
  have h := linearIndependent_iff_card_eq_finrank_span.mp hi
  rw [Fintype.card_coe] at h
  have he : Set.range (fun i : A => v i) = v '' (A : Set I) := by
    ext x
    simp
  rw [he] at h
  exact h.symm

@[simp] theorem dim_empty (F : Type) [Field F] [Module F W] (v : I → W) :
    dim F v ∅ = 0 := by
  have hem : ((∅ : Finset I) : Set I) = ∅ := by ext; simp
  unfold dim
  rw [hem,Set.image_empty,Submodule.span_empty]
  simp

theorem dim_mono (F : Type) [Field F] [Module F W] [FiniteDimensional F W]
    (v : I → W) {A B : Finset I} (h : A ⊆ B) : dim F v A ≤ dim F v B :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem dim_submodular [DecidableEq I] (F : Type) [Field F] [Module F W]
    [FiniteDimensional F W] (v : I → W) (A B : Finset I) :
    dim F v (A ∪ B) + dim F v (A ∩ B) ≤ dim F v A + dim F v B := by
  unfold dim
  rw [coe_union, Set.image_union, Submodule.span_union,
    ← Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (v '' (A : Set I)))
      (Submodule.span F (v '' (B : Set I)))]
  apply Nat.add_le_add_left
  apply Submodule.finrank_mono
  exact le_inf (Submodule.span_mono (Set.image_mono (Finset.inter_subset_left)))
    (Submodule.span_mono (Set.image_mono (Finset.inter_subset_right)))

end Ramsey.CellBasis
