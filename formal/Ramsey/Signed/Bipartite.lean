module
public import Ramsey.Signed.Decompose

/-! # Indexing bipartite matching endpoints and their complements -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r : ℕ}

def Bipacking (M : Finset (Edge r)) : Prop :=
  Set.InjOn Prod.fst (↑M : Set (Edge r)) ∧ Set.InjOn Prod.snd (↑M : Set (Edge r))

structure BiCover (M H : Finset (Edge r)) : Prop where
  sub : M ⊆ H
  pack : Bipacking M
  cover : ∀ e ∈ H, e.1 ∈ M.image Prod.fst ∨ e.2 ∈ M.image Prod.snd

theorem exists_bicover (H : Finset (Edge r)) : ∃ M, BiCover M H := by
  let D := H.powerset.filter Bipacking
  have hd : D.Nonempty := ⟨∅,by simp [D,Bipacking]⟩
  obtain ⟨M,hM,hm⟩ := exists_max_image D Finset.card hd
  obtain ⟨hs,hp⟩ := mem_filter.mp hM
  have hs' := mem_powerset.mp hs
  refine ⟨M,hs',hp,?_⟩
  intro e he
  by_contra! hh
  have hn : e ∉ M := fun h => hh.1 (mem_image.mpr ⟨e,h,rfl⟩)
  have aux (f : Edge r → Fin r) (hi : Set.InjOn f (↑M : Set (Edge r))) (ho : f e ∉ M.image f) :
      Set.InjOn f (↑(insert e M : Finset (Edge r))) := by
    rw [coe_insert,Set.injOn_insert (show e ∉ (↑M : Set (Edge r)) from hn)]
    exact ⟨hi,by simpa using ho⟩
  have hp' : Bipacking (insert e M) := ⟨aux _ hp.1 hh.1,aux _ hp.2 hh.2⟩
  have hle := hm (insert e M) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he hs'),hp'⟩)
  rw [card_insert_of_notMem hn] at hle
  omega

def picked (H : Finset (Edge r)) : Finset (Edge r) := Classical.choose (exists_bicover H)

theorem picked_spec (H : Finset (Edge r)) : BiCover (picked H) H :=
  Classical.choose_spec (exists_bicover H)

theorem picked_covers : CoversAll (picked (r:=r)) := by
  intro H e he
  rw [mem_touches]
  rcases (picked_spec H).cover e he with h|h
  · exact Or.inl (mem_union_left _ h)
  exact Or.inr (mem_union_right _ h)

end

section
variable {r t : ℕ}

def used (p : Fin t → Fin r) : Finset (Fin r) := univ.image p

@[simp] theorem mem_used {p : Fin t → Fin r} {i : Fin r} :
    i ∈ used p ↔ ∃ j, p j = i := by simp [used]

theorem used_self (p : Fin t → Fin r) (j : Fin t) : p j ∈ used p :=
  mem_used.mpr ⟨j,rfl⟩

theorem used_card {p : Fin t → Fin r} (hp : Injective p) : (used p).card = t := by
  rw [used,card_image_of_injective _ hp,card_univ,Fintype.card_fin]

structure CrossMatch (A B : Finset (Fin r)) (H : Finset (Edge r)) (t : ℕ) where
  p : Fin t → Fin r
  q : Fin t → Fin r
  pinj : Injective p
  qinj : Injective q
  leftSub : used p ⊆ A
  rightSub : used q ⊆ B
  diag : ∀ j, (p j,q j) ∈ H
  cover : ∀ e ∈ H, e.1 ∈ used p ∨ e.2 ∈ used q

variable {A B : Finset (Fin r)} {H M : Finset (Edge r)}

def BiCover.index (h : BiCover M H) (hs : H ⊆ A ×ˢ B) : CrossMatch A B H M.card := by
  let e : Fin M.card ≃ ↥M := M.equivFin.symm
  let p := fun i => (e i).val.1
  let q := fun i => (e i).val.2
  have hd (j) : (p j,q j) ∈ H := h.sub (e j).property
  refine ⟨p,q,?_,?_,?_,?_,hd,?_⟩
  · exact fun i j hij => e.injective (Subtype.ext
      (h.pack.1 (e i).property (e j).property hij))
  · exact fun i j hij => e.injective (Subtype.ext
      (h.pack.2 (e i).property (e j).property hij))
  · intro i hi
    obtain ⟨j,rfl⟩ := mem_used.mp hi
    exact (mem_product.mp (hs (hd j))).1
  · intro i hi
    obtain ⟨j,rfl⟩ := mem_used.mp hi
    exact (mem_product.mp (hs (hd j))).2
  · intro a ha
    rcases h.cover a ha with hL|hR
    · obtain ⟨b,hb,hba⟩ := mem_image.mp hL
      obtain ⟨j,hj⟩ := e.surjective ⟨b,hb⟩
      exact Or.inl (mem_used.mpr ⟨j,by rw [show p j = b.1 by simp [p,hj]]; exact hba⟩)
    · obtain ⟨b,hb,hba⟩ := mem_image.mp hR
      obtain ⟨j,hj⟩ := e.surjective ⟨b,hb⟩
      exact Or.inr (mem_used.mpr ⟨j,by rw [show q j = b.2 by simp [q,hj]]; exact hba⟩)

end

section
variable {r t n : ℕ}

theorem used_out {A : Finset (Fin r)} {p : Fin t → Fin r} {i : Fin r}
    (hi : i ∈ A \ used p) (X : Side r n) (x : Side t n) :
    extend p x X i = X i :=
  extend_apply' _ _ _ fun h => (mem_sdiff.mp hi).2 (mem_used.mpr h)

theorem used_size {A : Finset (Fin r)} {p : Fin t → Fin r} (hp : Injective p)
    (hs : used p ⊆ A) : (A \ used p).card + t = A.card := by
  have h := card_sdiff_add_card_eq_card hs
  rw [used_card hp] at h
  exact h

namespace CrossMatch

variable {A B : Finset (Fin r)} {H : Finset (Edge r)} (m : CrossMatch A B H t)

def restL := A \ used m.p
def restR := B \ used m.q

theorem leftSize : m.restL.card + t = A.card := used_size m.pinj m.leftSub

theorem rightSize : m.restR.card + t = B.card := used_size m.qinj m.rightSub

theorem totalSize : m.restL.card + m.restR.card + 2*t = A.card + B.card := by
  have := m.leftSize
  have := m.rightSize
  omega

include m in
theorem fits : t ≤ r := by
  have := m.leftSize
  have := row_limit A
  omega

theorem untouched {e : Edge r} (he : e ∈ m.restL ×ˢ m.restR) : e ∉ H := by
  intro hn
  rcases m.cover e hn with h|h
  · exact (mem_sdiff.mp (mem_product.mp he).1).2 h
  exact (mem_sdiff.mp (mem_product.mp he).2).2 h

end CrossMatch

end


end Ramsey.Signed
