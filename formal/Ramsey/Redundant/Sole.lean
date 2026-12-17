module
public import Ramsey.Redundant.Challenge
public import Ramsey.Critical.Cost

/-! # A unique minimum core witnessed outside the extra violation -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {σ I : Type} {B : I → Row σ} {C : Row σ}

def Covers (B : I → Row σ) : Prop := ∀ x, ∃ i, failure (B i) x ≠ 0

def Private (B : I → Row σ) (C : Row σ) : Prop :=
  ∀ i, ∃ x, failure C x = 0 ∧ ∀ j, failure (B j) x ≠ 0 → j = i

theorem cover_iff (B : I → Row σ) (s : Finset I) :
    (¬ ∃ x : σ → Bool, ∀ i ∈ s, ∃ l ∈ B i, x l.1 = l.2) ↔
      ∀ x, ∃ i ∈ s, failure (B i) x ≠ 0 := by
  simp only [failure_iff]
  push Not
  rfl

theorem of_private (hb : Covers B) (hp : Private B C) : UniqueCore B C := by
  intro U
  rw [cover_iff]
  constructor
  · intro h i
    obtain ⟨x,hx,honly⟩ := hp i
    obtain ⟨(_|j),hj,hy⟩ := h x
    · exact (hy hx).elim
    rw [honly j hy] at hj
    exact hj
  intro h x
  obtain ⟨i,hi⟩ := hb x
  exact ⟨some i,h i,hi⟩

variable [Fintype I]

theorem UniqueCore.covers (h : UniqueCore B C) : Covers B := by
  intro x
  let U : Finset (Option I) := univ.image some
  have hv : ∀ i, some i ∈ U := fun _ => mem_image_of_mem _ (mem_univ _)
  obtain ⟨i,hi,hx⟩ := (cover_iff _ _).mp ((h U).mpr hv) x
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact ⟨j,hx⟩

theorem UniqueCore.outside (h : UniqueCore B C) : Private B C := by
  intro i
  let U := (univ : Finset (Option I)).erase (some i)
  have he := (h U).not.mpr (fun hall => notMem_erase _ _ (hall i))
  rw [cover_iff] at he
  push Not at he
  obtain ⟨x,hx⟩ := he
  refine ⟨x,hx none (by simp [U]),?_⟩
  intro j hj
  by_contra hn
  exact hj (hx (some j) (by simp [U,hn]))

theorem UniqueCore.least (h : UniqueCore B C) :
    IsLeast (Core.coreSizes B) (Fintype.card I) ∧
    IsLeast (Core.coreSizes (more B C)) (Fintype.card I) := by
  let U : Finset (Option I) := univ.image some
  have he : U.card = Fintype.card I :=
    (card_image_of_injective (univ : Finset I) (Option.some_injective I)).trans card_univ
  constructor
  · constructor
    · refine ⟨univ,card_univ,(cover_iff _ _).mpr ?_⟩
      intro x
      obtain ⟨i,hi⟩ := h.covers x
      exact ⟨i,mem_univ _,hi⟩
    rintro _ ⟨S,rfl,hs⟩
    have hu : S = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨x,_,hx⟩ := h.outside i
      obtain ⟨j,hj,hf⟩ := (cover_iff _ _).mp hs x
      exact hx j hf ▸ hj
    simp [hu]
  constructor
  · exact ⟨U,he,(h U).mpr (fun _ => mem_image_of_mem _ (mem_univ _))⟩
  rintro _ ⟨S,rfl,hs⟩
  rw [← he]
  apply card_le_card
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (h S).mp hs j

end Ramsey.Redundant
