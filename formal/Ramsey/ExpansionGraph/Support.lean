module
public import Ramsey.ExpansionGraph.Goal

/-! # Failure of unique-neighbor expansion implies a small image -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
namespace Ramsey.ExpansionGraph

section
variable {P H : Type}

/-- Every occurrence of a port is counted, even when its value repeats. -/
def slots (A : Finset P) : Finset (P × Fin 16) := A ×ˢ univ

def entry (E : P → Fin 16 → H) (z : P × Fin 16) : H := E z.1 z.2

def reach (E : P → Fin 16 → H) (A : Finset P) : Finset H :=
  (slots A).image (entry E)

def countAt (E : P → Fin 16 → H) (A : Finset P) (h : H) : ℕ :=
  ((slots A).filter fun z => entry E z = h).card

theorem entries_sum (E : P → Fin 16 → H) (A : Finset P) :
    (∑ h ∈ reach E A, countAt E A h) = 16 * A.card := by
  have hm (z) (hz : z ∈ slots A) : entry E z ∈ reach E A :=
    mem_image_of_mem _ hz
  have hs := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
  simpa only [countAt,sum_const,smul_eq_mul,mul_one,slots,card_product,
    card_univ,Fintype.card_fin,Nat.mul_comm] using hs

variable [Fintype H]

theorem count_low {E : P → Fin 16 → H} {A : Finset P} {h : H}
    (hr : h ∈ reach E A) :
    2 ≤ countAt E A h + (if h ∈ unique E A then 1 else 0) := by
  obtain ⟨⟨p,j⟩,hz,he⟩ := mem_image.mp hr
  have hmem : (p,j) ∈ (slots A).filter (fun z => entry E z = h) :=
    mem_filter.mpr ⟨hz,he⟩
  have hc : 1 ≤ countAt E A h := card_pos.mpr ⟨_,hmem⟩
  by_cases ht : countAt E A h ≤ 1
  · have hu : h ∈ unique E A := by
      refine mem_filter.mpr ⟨mem_univ _,p,(mem_product.mp hz).1,
        mem_image.mpr ⟨j,mem_univ _,he⟩,?_⟩
      intro q hq hne
      obtain ⟨i,_,hi⟩ := mem_image.mp hne
      have hmem' : (q,i) ∈ (slots A).filter (fun z => entry E z = h) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hq,mem_univ _⟩,hi⟩
      exact congrArg Prod.fst (card_le_one.mp ht _ hmem' _ hmem)
    rw [ite_eq_left hu]
    omega
  omega

end

section
variable {P H : Type} [Fintype H]

theorem count_inequality (E : P → Fin 16 → H) (A : Finset P) :
    2*(reach E A).card ≤ 16*A.card + (unique E A).card := by
  have h := sum_le_sum (s:=reach E A) fun _ hr => count_low hr
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib,entries_sum,
    ← sum_filter,sum_const,smul_eq_mul,mul_one] at h
  exact h.trans (Nat.add_le_add_left (card_le_card (fun _ hm => (mem_filter.mp hm).2)) _)

def Inside (E : P → Fin 16 → H) (A : Finset P) (B : Finset H) : Prop :=
  ∀ p ∈ A, ∀ j, E p j ∈ B

theorem small_union {E : P → Fin 16 → H} {A : Finset P}
    (ha : 256*A.card ≤ Fintype.card H) (hf : (unique E A).card < 2*A.card) :
    ∃ B ∈ (univ : Finset H).powersetCard (9*A.card), Inside E A B := by
  have h := count_inequality E A
  have hr : (reach E A).card ≤ 9*A.card := by omega
  have hc : 9*A.card ≤ (univ : Finset H).card := by rw [card_univ]; omega
  obtain ⟨B,hb,hs,he⟩ := exists_subsuperset_card_eq (subset_univ _) hr hc
  refine ⟨B,mem_powersetCard.mpr ⟨hs,he⟩,?_⟩
  intro p hp j
  exact hb (mem_image.mpr ⟨(p,j),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩)

end



end Ramsey.ExpansionGraph
