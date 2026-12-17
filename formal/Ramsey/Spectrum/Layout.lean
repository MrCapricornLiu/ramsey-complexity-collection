module
public import Ramsey.Spectrum.Rows

/-! # Realizing each permitted row by containment of equal-size sets -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Function
namespace Ramsey.Spectrum

variable {I : Type} {b l g w s r h : ℕ} {D : Finset ℕ}

/-- A column is an l-subset of the b coordinates. Each allowed row
is recovered by evaluating at the union of the sets of its columns. -/
structure Layout (b l : ℕ) (E : Finset I → Prop) where
  cell : I → Finset (Fin b)
  size : ∀ i, (cell i).card = l
  inj : Injective cell
  exactRow : ∀ T, E T → ∀ i, cell i ⊆ T.biUnion cell → i ∈ T

theorem choose_sets {α : Type} [Fintype α] {n t : ℕ}
    (hc : Fintype.card α ≤ n.choose t) :
    ∃ q : α ↪ Finset (Fin n), ∀ i, (q i).card = t := by
  let S := powersetCard t (univ : Finset (Fin n))
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α:=α) (β:=↥S) (by
    simpa [S,card_powersetCard] using hc)
  exact ⟨f.trans (Embedding.subtype _),fun i => (mem_powersetCard.mp (f i).property).2⟩

/-- One pool for integer names. Four further pools for the four wire kinds. -/
structure Blocks (D : Finset ℕ) (b h g w s r : ℕ) where
  e : (Fin g ⊕ Kind × Fin w) ↪ Fin b
  key : ↥D ↪ Finset (Fin g)
  pos : Fin (h+1) ↪ Finset (Fin w)
  ck : ∀ i, (key i).card = s
  cp : ∀ i, (pos i).card = r
  nonempty : 1 ≤ r

namespace Blocks

variable (B : Blocks D b h g w s r)

def cell (p : Index D h) : Finset (Fin b) :=
  ((B.key p.1).image (fun i => B.e (.inl i))) ∪
    ((B.pos (slot p.2)).image (fun i => B.e (.inr (kind p.2,i))))

theorem key_mem (p : Index D h) (i : Fin g) :
    B.e (.inl i) ∈ B.cell p ↔ i ∈ B.key p.1 := by
  simp [cell,B.e.injective.eq_iff]

theorem pos_mem (p : Index D h) (c : Kind) (i : Fin w) :
    B.e (.inr (c,i)) ∈ B.cell p ↔ kind p.2 = c ∧ i ∈ B.pos (slot p.2) := by
  simp [cell,B.e.injective.eq_iff,and_comm]

theorem size (p : Index D h) : (B.cell p).card = s+r := by
  have hd : Disjoint ((B.key p.1).image (fun i => B.e (.inl i)))
      ((B.pos (slot p.2)).image (fun i => B.e (.inr (kind p.2,i)))) := by
    rw [disjoint_left]
    intro z hz ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    simp [B.e.injective.eq_iff] at ht
  rw [cell,card_union_of_disjoint hd,
    card_image_of_injective _ (fun _ _ he => Sum.inl.inj (B.e.injective he)),
    card_image_of_injective _ (fun _ _ he => (Prod.mk.inj (Sum.inr.inj (B.e.injective he))).2),
    B.ck,B.cp]

theorem wire_eq {x y : Wire h} (hk : kind x = kind y) (he : slot x = slot y) : x = y := by
  rcases x with _|⟨x,i⟩ <;> rcases y with _|⟨y,j⟩ <;> simp_all [kind,slot]

theorem extract {p : Index D h} {d : D} {R : Finset (Wire h)}
    (hr : Set.InjOn (kind (h:=h)) (R : Set (Wire h)))
    (hs : B.cell p ⊆ (tag d R).biUnion B.cell) : p ∈ tag d R := by
  have hk : p.1 = d := by
    apply B.key.injective
    apply eq_of_subset_of_card_le _ (by rw [B.ck,B.ck])
    intro z hz
    obtain ⟨_,hq,he⟩ := mem_biUnion.mp (hs ((B.key_mem p z).mpr hz))
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact (B.key_mem _ _).mp he
  have pick {z} (hz : z ∈ B.pos (slot p.2)) :
      ∃ j ∈ R, kind j = kind p.2 ∧ z ∈ B.pos (slot j) := by
    obtain ⟨_,hq,he⟩ := mem_biUnion.mp (hs ((B.pos_mem p _ z).mpr ⟨rfl,hz⟩))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact ⟨j,hj,(B.pos_mem _ _ _).mp he⟩
  have hn : (B.pos (slot p.2)).Nonempty := card_pos.mp (by rw [B.cp]; exact B.nonempty)
  obtain ⟨z,hz⟩ := hn
  obtain ⟨j,hj,hkind,_⟩ := pick hz
  have heq : slot p.2 = slot j := by
    apply B.pos.injective
    apply eq_of_subset_of_card_le _ (by rw [B.cp,B.cp])
    intro t ht
    obtain ⟨k,hk,hh,he⟩ := pick ht
    rwa [hr hk hj (hh.trans hkind.symm)] at he
  have hjp : j = p.2 := wire_eq hkind heq.symm
  exact mem_image.mpr ⟨j,hj,Prod.ext hk.symm hjp⟩

def layout : Layout b (s+r) (Allowed D h) where
  cell := B.cell
  size := B.size
  inj := by
    rintro p ⟨d,j⟩ he
    have ht : p ∈ tag d {j} := B.extract (R:={j}) (by simp [Set.InjOn]) (by
      simp [tag,he])
    simpa [tag] using ht
  exactRow := by
    rintro T ⟨d,R,hr,rfl⟩ p hp
    exact B.extract (different_kinds hr) hp

end Blocks

theorem exists_layout (hb : g+4*w ≤ b) (hr : 1 ≤ r)
    (hs : D.card ≤ g.choose s) (hw : h+1 ≤ w.choose r) :
    Nonempty (Layout b (s+r) (Allowed D h)) := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=Fin g ⊕ Kind × Fin w) (β:=Fin b)
    (by simpa [Kind,Fintype.card_sum,Fintype.card_prod] using hb)
  obtain ⟨key,hk⟩ := choose_sets (α:=↥D) (n:=g) (t:=s) (by simpa using hs)
  obtain ⟨pos,hp⟩ := choose_sets (α:=Fin (h+1)) (n:=w) (t:=r) (by simpa using hw)
  let B : Blocks D b h g w s r := ⟨e,key,pos,hk,hp,hr⟩
  exact ⟨B.layout⟩

end Ramsey.Spectrum
