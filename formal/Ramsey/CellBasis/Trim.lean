module
public import Ramsey.CellBasis.Rank

/-! # Two candidates for one point cannot both be essential -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellBasis
open Parity CellTree

variable {X C W F : Type} [DecidableEq X] [DecidableEq C]
  [Field F] [AddCommGroup W] [Module F W]

/-- Restrict a set of candidate pairs to the points of S. -/
def fibres (A : Finset (X × C)) (S : Finset X) : Finset (X × C) :=
  A.filter fun e => e.1 ∈ S

omit [DecidableEq C] in
@[simp] theorem mem_fibres {A : Finset (X × C)} {S : Finset X} {e : X × C} :
    e ∈ fibres A S ↔ e ∈ A ∧ e.1 ∈ S := mem_filter

def Hall (F : Type) [Field F] [Module F W]
    (v : X × C → W) (A : Finset (X × C)) : Prop :=
  ∀ S : Finset X, S.card ≤ dim F v (fibres A S)

variable {A : Finset (X × C)} {S T : Finset X} {a b : X × C} {v : X × C → W}

theorem untouched (h : a.1 ∉ S) : fibres (A.erase a) S = fibres A S := by
  ext e
  simp only [mem_fibres, mem_erase]
  constructor
  · exact fun ⟨⟨_,ha⟩,hs⟩ => ⟨ha,hs⟩
  · exact fun ⟨ha,hs⟩ => ⟨⟨fun he => h (he ▸ hs),ha⟩,hs⟩

theorem deletion_witness (hA : Hall F v A) (ha : ¬ Hall F v (A.erase a)) :
    ∃ S : Finset X, a.1 ∈ S ∧ dim F v (fibres (A.erase a) S) < S.card := by
  unfold Hall at ha
  push Not at ha
  obtain ⟨S,hs⟩ := ha
  refine ⟨S,?_,hs⟩
  by_contra hn
  rw [untouched hn] at hs
  exact hs.not_ge (hA S)

theorem union_survives (hab : a.1 = b.1) (hne : a ≠ b)
    (ha : a.1 ∈ S) (hb : b.1 ∈ T) :
    fibres A (S ∪ T) ⊆ fibres (A.erase a) S ∪ fibres (A.erase b) T := by
  intro e he
  obtain ⟨hm,hx⟩ := mem_fibres.mp he
  rcases mem_union.mp hx with hs | ht
  · by_cases h : e = a
    · subst e
      exact mem_union_right _ (mem_fibres.mpr ⟨mem_erase.mpr ⟨hne,hm⟩,hab.symm ▸ hb⟩)
    · exact mem_union_left _ (mem_fibres.mpr ⟨mem_erase.mpr ⟨h,hm⟩,hs⟩)
  · by_cases h : e = b
    · subst e
      exact mem_union_left _ (mem_fibres.mpr ⟨mem_erase.mpr ⟨hne.symm,hm⟩,hab ▸ ha⟩)
    · exact mem_union_right _ (mem_fibres.mpr ⟨mem_erase.mpr ⟨h,hm⟩,ht⟩)

theorem inter_survives (hab : a.1 = b.1) :
    fibres A ((S ∩ T).erase a.1) ⊆ fibres (A.erase a) S ∩ fibres (A.erase b) T := by
  intro e he
  obtain ⟨hm,hx⟩ := mem_fibres.mp he
  obtain ⟨hn,hst⟩ := mem_erase.mp hx
  have hna : e ≠ a := fun h => hn (congrArg Prod.fst h)
  have hnb : e ≠ b := fun h => hn ((congrArg Prod.fst h).trans hab.symm)
  exact mem_inter.mpr
    ⟨mem_fibres.mpr ⟨mem_erase.mpr ⟨hna,hm⟩,(mem_inter.mp hst).1⟩,
      mem_fibres.mpr ⟨mem_erase.mpr ⟨hnb,hm⟩,(mem_inter.mp hst).2⟩⟩

/-- The two rank deficits cannot coexist. The union keeps all candidates,
and the intersection loses candidates at only the common point. -/
theorem essential_unique [FiniteDimensional F W] (hA : Hall F v A)
    (ha : ¬ Hall F v (A.erase a)) (hb : ¬ Hall F v (A.erase b))
    (hab : a.1 = b.1) : a = b := by
  by_contra hne
  obtain ⟨S,hS,ha'⟩ := deletion_witness hA ha
  obtain ⟨T,hT,hb'⟩ := deletion_witness hA hb
  have hU := (hA (S ∪ T)).trans (dim_mono F v (union_survives hab hne hS hT))
  have hI := (hA ((S ∩ T).erase a.1)).trans (dim_mono F v (inter_survives hab))
  have hsub := (Nat.add_le_add hU hI).trans
    (dim_submodular F v (fibres (A.erase a) S) (fibres (A.erase b) T))
  have hmem : a.1 ∈ S ∩ T := mem_inter.mpr ⟨hS,hab.symm ▸ hT⟩
  have hcard := card_erase_add_one hmem
  have hsum := card_union_add_card_inter S T
  omega

end Ramsey.CellBasis
