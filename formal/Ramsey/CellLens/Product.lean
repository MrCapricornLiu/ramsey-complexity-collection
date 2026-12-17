module
public import Ramsey.CellLens.Interpolation

/-! # Combining global interpolation with lower-degree interpolation on a subset -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellLens
open Parity CellDag

variable {m p q : ℕ} {S : Finset (Vert m)}

def combine (S : Finset (Vert m)) (J H : Fin 100 → Finset (Vert m))
    (i : Fin 10000) : Finset (Vert m) :=
  let ij := (finProdFinEquiv (m:=100) (n:=100)).symm i
  J ij.1 ∩ (Sᶜ ∪ H ij.2)

theorem combine_subset (S : Finset (Vert m)) (J H : Fin 100 → Finset (Vert m))
    (i : Fin 10000) :
    combine S J H i ⊆ J ((finProdFinEquiv (m:=100) (n:=100)).symm i).1 :=
  inter_subset_left

theorem combine_inter (S : Finset (Vert m)) (J H : Fin 100 → Finset (Vert m))
    (i : Fin 10000) :
    combine S J H i ∩ S ⊆ H ((finProdFinEquiv (m:=100) (n:=100)).symm i).2 := by
  intro x hx
  obtain ⟨hi,hs⟩ := mem_inter.mp hx
  exact (mem_union.mp (mem_inter.mp hi).2).resolve_left (fun hc => mem_compl.mp hc hs)

theorem second_factor {H : Fin 100 → Finset (Vert m)} (hq : q ≤ 100)
    (hf : ∀ x ∈ S, (univ.filter fun i => x ∈ H i).card = q) (v : Vert m) :
    q ≤ (univ.filter fun i => v ∈ Sᶜ ∪ H i).card := by
  by_cases hv : v ∈ S
  · simpa [hv] using (hf v hv).ge
  · simpa [hv] using hq

theorem combine_freq {J H : Fin 100 → Finset (Vert m)}
    (hJ : ∀ x, (univ.filter fun i => x ∈ J i).card = 99)
    (hq : q ≤ 100) (hH : ∀ x ∈ S, (univ.filter fun i => x ∈ H i).card = q)
    (v : Vert m) :
    99 * q ≤ (univ.filter fun i => v ∈ combine S J H i).card := by
  let A := univ.filter fun i => v ∈ J i
  let B := univ.filter fun j => v ∈ Sᶜ ∪ H j
  have ha : A.card = 99 := hJ v
  have hb : q ≤ B.card := second_factor hq hH v
  calc
    _ ≤ (A ×ˢ B).card := by rw [card_product,ha]; exact Nat.mul_le_mul_left _ hb
    _ ≤ _ := by
      let e : Fin 100 × Fin 100 ≃ Fin 10000 := finProdFinEquiv
      apply card_le_card_of_injOn e _ e.injective.injOn
      intro ij hij
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [combine,e,Equiv.symm_apply_apply]
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩

theorem combine_lens {J H : Fin 100 → Finset (Vert m)}
    (hJ : ∀ i, Interp (degree m - 1) (J i))
    (hJfreq : ∀ x, (univ.filter fun i => x ∈ J i).card = 99)
    (hH : ∀ i, Interp (CellDag.half m) (H i))
    (hHfreq : ∀ x ∈ S, (univ.filter fun i => x ∈ H i).card = q)
    (hq : q ≤ 100) (hr : CellDag.rate p ≤ 99 * q) : Lens S p (combine S J H) := by
  exact ⟨fun i => interp_subset (hJ _) (combine_subset S J H i),
    fun i => interp_subset (hH _) (combine_inter S J H i),
    fun v => hr.trans (combine_freq hJfreq hq hHfreq v)⟩

end Ramsey.CellLens
