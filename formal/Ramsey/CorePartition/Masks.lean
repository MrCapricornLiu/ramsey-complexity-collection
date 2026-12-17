module
public import Ramsey.CorePartition.SeedGoal

/-! # Shared seed coordinates indexed by ordered pairs of groups -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

open ReserveJanson (Index Token Placement)

variable {k M : ℕ} {G : Type} {g : Fin k → G} {E : G → G → Prop}

theorem mem_retained {a : Index k} :
    a ∈ retained g E ↔ a.1 < a.2 ∧ E (g a.1) (g a.2) := by simp [retained]

theorem masks [Fintype G] (hG : Fintype.card G ≤ M) (hM : M ≤ k)
    (g : Fin k → G) (hd : ∀ a, ¬ E a a) (hs : ∀ a b, E a b ↔ E b a) :
    ∃ K : Fin k → Finset (Index k),
      (∀ i, (K i).card ≤ M^2) ∧
      (∀ a ∈ retained g E, Disjoint (K a.1) (K a.2)) ∧
      (∀ i j, i < j → (i,j) ∉ retained g E → ∃ a ∈ K i, a ∈ K j) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card G ≤ Fintype.card (Fin k) by
      rw [Fintype.card_fin]; exact hG.trans hM)
  let emb := e.prodMap e
  let S := fun i => univ.filter (fun a : G × G => ¬ E a.1 a.2 ∧ (a.1 = g i ∨ a.2 = g i))
  let K : Fin k → Finset (Index k) := fun i => (S i).image emb
  refine ⟨K,fun i => ?_,?_,?_⟩
  · refine card_image_le.trans ((card_le_univ (S i)).trans ?_)
    rw [Fintype.card_prod,sq]
    exact Nat.mul_le_mul hG hG
  · intro a ha
    have he := (mem_retained.mp ha).2
    have hn : g a.1 ≠ g a.2 := by
      intro h
      rw [h] at he
      exact hd _ he
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨s,hs₁,hx'⟩ := mem_image.mp hx
    obtain ⟨t,ht₁,hy'⟩ := mem_image.mp hy
    have : s = t := emb.injective (hx'.trans hy'.symm)
    subst t
    obtain ⟨hne,hi⟩ := (mem_filter.mp hs₁).2
    rcases hi with hi | hi <;> rcases (mem_filter.mp ht₁).2.2 with hj | hj
    · exact hn (hi.symm.trans hj)
    · exact hne (by rw [hi,hj]; exact he)
    · exact hne (by rw [hi,hj]; exact (hs _ _).mp he)
    exact hn (hi.symm.trans hj)
  intro i j hij hno
  have hn : ¬ E (g i) (g j) := fun h => hno (mem_retained.mpr ⟨hij,h⟩)
  refine ⟨emb (g i,g j),mem_image.mpr ⟨_,?_,rfl⟩,mem_image.mpr ⟨_,?_,rfl⟩⟩
  · exact mem_filter.mpr ⟨mem_univ _,hn,Or.inl rfl⟩
  exact mem_filter.mpr ⟨mem_univ _,hn,Or.inr rfl⟩

end Ramsey.CorePartition
