module
public import Ramsey.CellDag.Lens

/-! # Extending prescribed values and separating one additional point -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellLens
open Parity CellDag

variable {m d : ℕ} {T S : Finset (Vert m)}

theorem interp_subset (h : Interp d T) (hsub : S ⊆ T) : Interp d S := by
  intro x hx
  obtain ⟨f,hf,ht⟩ := h x (hsub hx)
  exact ⟨f,hf,fun y hy => ht y (hsub hy)⟩

theorem sum_indicators {f : T → Func (Fin m)}
    (h : ∀ j : T, ∀ y ∈ T, f j y = if y = j.val then 1 else 0)
    (a : Vert m → K) (y : Vert m) (hy : y ∈ T) :
    (∑ j : T, a j.val • f j) y = a y := by
  rw [Finset.sum_apply,Fintype.sum_eq_single (⟨y,hy⟩ : T)]
  · simp [Pi.smul_apply,h _ _ hy]
  · intro j hj
    have hn : y ≠ j.val := fun e => hj (Subtype.ext e.symm)
    simp [Pi.smul_apply,h _ _ hy,hn]

theorem extend_values (h : Interp d T) (a : Vert m → K) :
    ∃ f ∈ V (Fin m) d, ∀ y ∈ T, f y = a y := by
  choose f hf ht using fun j : T => h j.val j.property
  exact ⟨∑ j : T, a j.val • f j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hf j),
    sum_indicators ht a⟩

theorem extend_on (h : Interp d T) (p : Vert m → Prop) :
    ∃ f ∈ V (Fin m) d, ∀ y ∈ T, f y = if p y then 1 else 0 :=
  extend_values h (fun y => if p y then 1 else 0)

theorem extend_vanishing (h : Interp d T) {x : Vert m} (hx : x ∉ T) (a : Vert m → K) :
    ∃ f ∈ V (Fin m) (d+1), f x = 0 ∧ ∀ y ∈ T, f y = a y := by
  have hs (j : T) : ∃ f ∈ V (Fin m) (d+1), f x = 0 ∧
      ∀ y ∈ T, f y = if y = j.val then 1 else 0 := by
    obtain ⟨p,hp,he⟩ := h j.val j.property
    have hn : x ≠ j.val := fun e => hx (e.symm ▸ j.property)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    refine ⟨p * CellBasis.mismatch x i,mul_V hp (CellBasis.mismatch_low _ _),?_,?_⟩
    · simp [CellBasis.mismatch]
    · intro y hy
      rw [Pi.mul_apply,he _ hy]
      by_cases e : y = j.val
      · simp [e,CellBasis.mismatch,hi]
      · simp [e]
  choose f hf hz ht using hs
  refine ⟨∑ j : T, a j.val • f j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hf j),?_,sum_indicators ht a⟩
  simp [Finset.sum_apply,hz]

theorem separate (h : Interp d T) {x : Vert m} (hx : x ∉ T) :
    ∃ f ∈ V (Fin m) (d+1), f x = 0 ∧ ∀ y ∈ T, f y = 1 :=
  extend_vanishing h hx (fun _ => 1)

end Ramsey.CellLens
