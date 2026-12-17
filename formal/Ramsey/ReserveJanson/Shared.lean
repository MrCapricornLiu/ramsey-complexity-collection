module
public import Ramsey.ReserveJanson.SpreadGoal

/-! # Shared bits are exactly the reserved pairs inside the agreement set -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem shared : SharedGoal := by
  intro I X V B _ _ F key v hd
  let f (x : X) (p : I × I) := key p (v x p.1) (v x p.2)
  have hi (x : X) : Set.InjOn (f x) F := by
    intro p hp q hq he
    exact (hd p hp q hq _ _ _ _ he).1
  refine ⟨fun x => card_image_of_injOn (hi x), ?_⟩
  intro x y
  let U := agree v x y
  let E := F.filter fun p => p.1 ∈ U ∧ p.2 ∈ U
  have he : reserved F key v x ∩ reserved F key v y = E.image (f x) := by
    ext b
    constructor
    · intro hb
      obtain ⟨hx,hy⟩ := mem_inter.mp hb
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,heq⟩ := mem_image.mp hy
      obtain ⟨rfl,h₁,h₂⟩ := hd p hp q hq _ _ _ _ heq.symm
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp,
        mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩,rfl⟩
    intro hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
    refine mem_inter.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩, mem_image.mpr ⟨p,hp,?_⟩⟩
    unfold f
    rw [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2]
  rw [he]
  exact card_image_of_injOn ((hi x).mono (show (E : Set (I × I)) ⊆ F from filter_subset _ _))

variable {I : Type} [LinearOrder I] {F : Finset (I × I)}

private theorem edges_eq (F : Finset (I × I)) (U : Finset I) :
    edges F U = (F.filter fun p => p.1 ∈ U ∧ p.2 ∈ U).card := by
  unfold edges
  congr 1
  ext p
  simp

theorem edges_le (ho : ∀ p ∈ F, p.1 < p.2) (U : Finset I) :
    edges F U ≤ U.card.choose 2 := by
  rw [edges_eq, ← card_product_filter_lt]
  apply card_le_card
  intro p hp
  obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩, ho p hp⟩

theorem edges_pair (ho : ∀ p ∈ F, p.1 < p.2) {U : Finset I}
    (hU : U.card = 2) (he : 0 < edges F U) :
    ∃ p ∈ F, p.1 ≠ p.2 ∧ U = {p.1,p.2} := by
  rw [edges_eq] at he
  obtain ⟨p,hp⟩ := card_pos.mp he
  obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
  have hn := (ho p hp).ne
  refine ⟨p,hp,hn,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset h₁ (singleton_subset_iff.mpr h₂)
  simp [hU, hn]

end Ramsey.ReserveJanson
