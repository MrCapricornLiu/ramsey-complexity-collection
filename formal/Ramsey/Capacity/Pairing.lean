module
public import Ramsey.Capacity.Terminal

/-! # Disjoint pairs of equal colours -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {α β : Type} {m d r : ℕ}
variable {U : Finset α} {J J' : Finset (α × α)} {hue : α → β}

structure Pairing (hue : α → β) (U : Finset α) (J : Finset (α × α)) : Prop where
  left : ∀ e ∈ J, e.1 ∈ U
  right : ∀ e ∈ J, e.2 ∈ U
  agree : ∀ e ∈ J, hue e.1 = hue e.2
  fst : Set.InjOn Prod.fst (J : Set (α × α))
  snd : Set.InjOn Prod.snd (J : Set (α × α))
  apart : ∀ e ∈ J, ∀ f ∈ J, e.1 ≠ f.2

theorem Pairing.sub (t : Pairing hue U J) (h : J' ⊆ J) : Pairing hue U J' :=
  ⟨fun _ e => t.left _ (h e), fun _ e => t.right _ (h e), fun _ e => t.agree _ (h e),
   t.fst.mono (coe_subset.mpr h), t.snd.mono (coe_subset.mpr h),
   fun _ e _ f => t.apart _ (h e) _ (h f)⟩

theorem Pairing.make [Fintype β] (hue : α → β) (U : Finset α) (r : ℕ)
    (h : 2*r + Fintype.card β ≤ U.card) :
    ∃ J, Pairing hue U J ∧ J.card = r := by
  induction r generalizing U with
  | zero =>
    refine ⟨∅,?_,card_empty⟩
    constructor <;> simp
  | succ r ih =>
    have hβ : (univ : Finset β).card < U.card := by rw [card_univ]; omega
    obtain ⟨x,hx,y,hy,hxy,hh⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=hue) hβ
      (fun _ _ => mem_univ _)
    let V := (U.erase x).erase y
    have hv : 2*r+Fintype.card β ≤ V.card := by
      rw [show V.card = (U.erase x).card-1 from card_erase_of_mem
        (mem_erase.mpr ⟨hxy.symm,hy⟩),card_erase_of_mem hx]
      omega
    obtain ⟨J,t,n⟩ := ih V hv
    have e (a : α) (ha : a ∈ V) : a ≠ y ∧ a ≠ x ∧ a ∈ U := by
      simpa only [V,mem_erase] using ha
    have hn : (x,y) ∉ J := fun g => (e _ (t.left _ g)).2.1 rfl
    refine ⟨insert (x,y) J,?_,by rw [card_insert_of_notMem hn,n]⟩
    constructor
    · intro a f
      rcases mem_insert.mp f with rfl|g
      · exact hx
      exact (e _ (t.left a g)).2.2
    · intro a f
      rcases mem_insert.mp f with rfl|g
      · exact hy
      exact (e _ (t.right a g)).2.2
    · intro a f
      rcases mem_insert.mp f with rfl|g
      · exact hh
      exact t.agree _ g
    · rw [coe_insert, Set.injOn_insert (show (x,y) ∉ (J : Set (α × α)) from hn)]
      refine ⟨t.fst,?_⟩
      rintro ⟨a,ha,ex⟩
      exact (e _ (t.left a ha)).2.1 ex
    · rw [coe_insert, Set.injOn_insert (show (x,y) ∉ (J : Set (α × α)) from hn)]
      refine ⟨t.snd,?_⟩
      rintro ⟨a,ha,ey⟩
      exact (e _ (t.right a ha)).1 ey
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
      · exact hxy
      · exact (e _ (t.right _ v)).2.1.symm
      · exact (e _ (t.left _ u)).1
      · exact t.apart _ u _ v

theorem Pairing.extract [DecidableEq β] (t : Pairing hue U J) (hr : r ≤ J.card) :
    ∃ V ⊆ U, V.card = 2*r ∧ (V.image hue).card ≤ r := by
  obtain ⟨K,hk,n⟩ := exists_subset_card_eq hr
  have p := t.sub hk
  refine ⟨K.image Prod.fst ∪ K.image Prod.snd,?_,?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact p.left _ he
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact p.right _ he
  · have hd : Disjoint (K.image Prod.fst) (K.image Prod.snd) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      obtain ⟨f,hf,ef⟩ := mem_image.mp hb
      exact p.apart _ he _ hf ef.symm
    rw [card_union_of_disjoint hd,card_image_of_injOn p.fst,card_image_of_injOn p.snd,n,two_mul]
  · refine (card_le_card (t:=K.image (hue ∘ Prod.fst)) ?_).trans (card_image_le.trans n.le)
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    rcases mem_union.mp ha with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ he
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨e,he,p.agree _ he⟩

theorem Board.savePairs {F : Type} [Field F] (B : Board m d F) (T : Finset (Slot m d))
    (J : Finset (Vert m × Vert m)) (t : Pairing B.hue T.toRight J) (hr : r ≤ J.card) :
    Cap B.prem (B.room T) (T.card-r)
      (3*m+price d+2*T.card+3*r*price d) := by
  obtain ⟨V,hv,n,hh⟩ := t.extract hr
  exact B.save T V hv n hh

end Ramsey.Capacity
