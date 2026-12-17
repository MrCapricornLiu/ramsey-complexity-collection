module
public import Ramsey.Expansion.Neighborhood

/-! # The maximal set of pigeons whose unique neighbours are covered -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

variable {P H F : Type} [Field F] [Fintype H] {E : P → Fin 16 → H} {R : ℕ}

theorem mem_unique {A : Finset P} {h : H} :
    h ∈ unique E A ↔ ∃ p ∈ A, h ∈ neigh E p ∧
      ∀ q ∈ A, h ∈ neigh E q → q = p := by
  unfold ExpansionGraph.unique
  exact ⟨fun hh => (mem_filter.mp hh).2,fun hh => mem_filter.mpr ⟨mem_univ _,hh⟩⟩

theorem unique_union (E : P → Fin 16 → H) (A B : Finset P) :
    unique E (A ∪ B) ⊆ unique E A ∪ unique E B := by
  intro h hh
  obtain ⟨p,hp,he,hu⟩ := mem_unique.mp hh
  rcases mem_union.mp hp with ha | hb
  · exact mem_union_left _ (mem_unique.mpr ⟨p,ha,he,fun q hq => hu q (mem_union_left _ hq)⟩)
  · exact mem_union_right _ (mem_unique.mpr ⟨p,hb,he,fun q hq => hu q (mem_union_right _ hq)⟩)

def covered (E : P → Fin 16 → H) (R : ℕ) (S : Finset H) (A : Finset P) : Prop :=
  A.card ≤ R ∧ unique E A ⊆ S

theorem covered_empty (E : P → Fin 16 → H) (R : ℕ) (S : Finset H) : covered E R S ∅ :=
  ⟨by simp,fun _ hh => by obtain ⟨p,hp,_⟩ := mem_unique.mp hh; simp at hp⟩

theorem covered.card {S : Finset H} {A : Finset P} (h : covered E R S A)
    (he : Expand E R) : 2*A.card ≤ S.card :=
  (he A h.1).trans (card_le_card h.2)

theorem covered.union {S : Finset H} {A B : Finset P} (ha : covered E R S A)
    (hb : covered E R S B) (he : Expand E R) (hs : S.card ≤ R) :
    covered E R S (A ∪ B) := by
  have h1 := ha.card he
  have h2 := hb.card he
  exact ⟨(card_union_le _ _).trans (by omega),
    (unique_union E A B).trans (union_subset ha.2 hb.2)⟩

variable [Fintype P]

def core (E : P → Fin 16 → H) (R : ℕ) (S : Finset H) : Finset P :=
  univ.filter fun p => ∃ A, covered E R S A ∧ p ∈ A

theorem mem_core {S : Finset H} {p : P} :
    p ∈ core E R S ↔ ∃ A, covered E R S A ∧ p ∈ A := by simp [core]

theorem covered.subset_core {S : Finset H} {A : Finset P} (ha : covered E R S A) :
    A ⊆ core E R S := fun _ hp => mem_core.mpr ⟨_,ha,hp⟩

theorem core_mono (E : P → Fin 16 → H) (R : ℕ) {S T : Finset H} (hst : S ⊆ T) :
    core E R S ⊆ core E R T := by
  intro p hp
  obtain ⟨A,ha,hm⟩ := mem_core.mp hp
  exact mem_core.mpr ⟨A,⟨ha.1,ha.2.trans hst⟩,hm⟩

theorem covered_core (he : Expand E R) {S : Finset H} (hs : S.card ≤ R) :
    covered E R S (core E R S) := by
  let T := univ.filter (covered E R S)
  have ht : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,covered_empty E R S⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image T Finset.card ht
  have hA := (mem_filter.mp ha).2
  have e : core E R S = A := by
    refine Subset.antisymm ?_ hA.subset_core
    intro p hp
    obtain ⟨B,hb,hp⟩ := mem_core.mp hp
    have h := hm (A ∪ B) (mem_filter.mpr ⟨mem_univ _,hA.union hb he hs⟩)
    have h' := eq_of_subset_of_card_le (subset_union_left (s₁ := A) (s₂ := B)) h
    exact h'.symm ▸ mem_union_right A hp
  rw [e]
  exact hA

theorem card_core (he : Expand E R) {S : Finset H} (hs : S.card ≤ R) :
    2*(core E R S).card ≤ S.card :=
  (covered_core he hs).card he

theorem core_empty (he : Expand E R) : core E R ∅ = ∅ := by
  have h := card_core he (show (∅ : Finset H).card ≤ R by simp)
  simp at h
  exact h

theorem delete_step {S : Finset H} {A : Finset P} (he : Expand E R)
    (hs : S.card ≤ R) (ha : A.card ≤ R) (hc : core E R S ⊆ A)
    (hn : A ≠ core E R S) :
    ∃ p ∈ A, core E R S ⊆ A.erase p ∧
      ∃ h ∈ neigh E p, h ∉ S ∧ h ∉ neighborhood E (A.erase p) := by
  have ht : ¬ unique E A ⊆ S :=
    fun hu => hn (Subset.antisymm (covered.subset_core ⟨ha,hu⟩) hc)
  obtain ⟨h,hu,hns⟩ := Finset.not_subset.mp ht
  obtain ⟨p,hp,hh,huniq⟩ := mem_unique.mp hu
  have hpc : p ∉ core E R S := by
    intro hm
    exact hns ((covered_core he hs).2
      (mem_unique.mpr ⟨p,hm,hh,fun q hq => huniq q (hc hq)⟩))
  refine ⟨p,hp,fun q hq => mem_erase.mpr ⟨ne_of_mem_of_not_mem hq hpc,hc hq⟩,h,hh,hns,?_⟩
  intro hm
  obtain ⟨q,hq,heq⟩ := mem_neighborhood.mp hm
  obtain ⟨hne,hqa⟩ := mem_erase.mp hq
  exact hne (huniq q hqa heq)

/-- Peeling all pigeons outside the core preserves the reduced function. -/
theorem reduce_core {S : Finset H} {A : Finset P} (he : Expand E R)
    (hs : S.card ≤ R) (ha : A.card ≤ R) (hc : core E R S ⊆ A)
    {f : Func P H F} (hf : Uses S f) :
    reduce E F A f = reduce E F (core E R S) f := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    by_cases hn : A = core E R S
    · rw [hn]
    obtain ⟨p,hp,ht,h,hh,hnS,hnA⟩ := delete_step he hs ha hc hn
    calc
      _ = reduce E F (insert p (A.erase p)) f := by rw [insert_erase hp]
      _ = reduce E F (A.erase p) f := reduce_insert hf hnS hnA hh
      _ = _ := ih _ (erase_ssubset hp) (le_trans (card_le_card (erase_subset p A)) ha) ht

end Ramsey.Expansion
