module
public import Ramsey.CellBasis.Trim

/-! # Independent linear representatives of a finite family -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellBasis
open Parity CellTree

variable {X C W F : Type} [DecidableEq X] [DecidableEq C]
  [Field F] [AddCommGroup W] [Module F W]
  {v : X × C → W} {A : Finset (X × C)}

omit [DecidableEq C] in
theorem Hall.contains (hA : Hall F v A) (x : X) : ∃ c : C, (x,c) ∈ A := by
  have h := hA {x}
  by_contra! hn
  have e : fibres A {x} = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨y,c⟩ he
    obtain ⟨hm,hy⟩ := mem_fibres.mp he
    have hey : y = x := mem_singleton.mp hy
    subst y
    exact hn c hm
  rw [e,dim_empty,card_singleton] at h
  omega

theorem Hall.minimize (hA : Hall F v A) :
    ∃ B : Finset (X × C), B ⊆ A ∧ Hall F v B ∧
      ∀ b ∈ B, ¬ Hall F v (B.erase b) := by
  let U := A.powerset.filter (Hall F v)
  have hu : U.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hA⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image U Finset.card hu
  obtain ⟨hBA,hall⟩ := mem_filter.mp hB
  have hsub := mem_powerset.mp hBA
  refine ⟨B,hsub,hall,?_⟩
  intro b hb h
  exact (card_erase_lt_of_mem hb).not_ge (hmin _
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),h⟩))

/-- A finite linear version of Hall's theorem. The hypothesis is imposed
on the given menu of pairs, which need not be a Cartesian product. -/
theorem Hall.representatives [Fintype X] [FiniteDimensional F W] (hA : Hall F v A) :
    ∃ f : X → C, (∀ x, (x,f x) ∈ A) ∧ LinearIndependent F (fun x => v (x,f x)) := by
  obtain ⟨B,hBA,hB,he⟩ := hA.minimize
  choose f hf using hB.contains
  refine ⟨f,fun x => hBA (hf x),linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
  have hfull : fibres B univ = B := by ext e; simp
  have h := hB univ
  rw [card_univ,hfull] at h
  have hrange : v '' (B : Set (X × C)) ⊆ Set.range (fun x => v (x,f x)) := by
    rintro _ ⟨b,hb,rfl⟩
    have eq : (b.1,f b.1) = b :=
      essential_unique hB (he _ (hf b.1)) (he b hb) rfl
    exact ⟨b.1,congrArg v eq⟩
  exact h.trans (Submodule.finrank_mono (Submodule.span_mono hrange))

end Ramsey.CellBasis
