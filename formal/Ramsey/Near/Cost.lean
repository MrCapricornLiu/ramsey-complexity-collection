module
public import Ramsey.Near.Products
public import Ramsey.Near.Tree

/-! # One price for the two input conventions at low degree -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset Module
namespace Ramsey.Near
open Parity (K V Func)
open Local

variable {m r d : ℕ} {g : RG m} {U A : Finset (Idx m)}

theorem costs (hd : 1 ≤ d) (hu : Covers g U) (hr : Repairs g d U A) :
    Costs g d A.card := by
  refine ⟨?_,products hd hu hr⟩
  obtain ⟨n,hn,t⟩ := (tree hd hu hr).clauseTree
  have hprod := t.products
  rw [supported_ramsey] at hprod
  obtain ⟨π,hπ⟩ := hprod
  refine ⟨n,hn,t,t.respc,?_,π,by omega⟩
  rw [StrictResPC.cnf_iff K hd,Core.range_eq]
  exact t.respc

def checks (m r : ℕ) := finrank K (Module.Dual K (Check m r))

/-- A different basis may be used for each position pair. -/
theorem enlarge (h : Rich g r) (hr : 1 ≤ r) (hd : 2*m ≤ r+d) (hd' : 1 ≤ d)
    (U : Finset (Idx m)) :
    ∃ A : Finset (Idx m), U ⊆ A ∧ A.card ≤ U.card + Fintype.card (Pairs m) * checks m r ∧
      Repairs g d U A := by
  let _ : FiniteDimensional K (Check m r) := inferInstance
  let S (i : Pairs m) := {w | (i,w) ∈ U}
  choose E hc he using fun i => complete (col g r) (no_coloop h hr) (S i)
  let D (i : Pairs m) := (E i).image (Prod.mk i)
  let A := U ∪ univ.biUnion D
  refine ⟨A,subset_union_left,?_,?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [← Finset.card_univ]
    exact card_biUnion_le_card_mul univ D _ fun i _ => card_image_le.trans (hc i)
  rintro ⟨i,z⟩ hz
  obtain ⟨b,hb,hs,hw⟩ := he i z hz
  refine ⟨b,hb,?_,low i hw hd hd'⟩
  intro w hbw
  rcases hs w hbw with h|h
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ h⟩)

theorem deterministic {u : ℕ} (hu : u ∈ Core.coreSizes (Core.signed g))
    (h : Rich g r) (hr : 1 ≤ r) (hd : 2*m ≤ r+d) (hd' : 1 ≤ d) :
    ∃ v, u ≤ v ∧ v ≤ u + Fintype.card (Pairs m) * checks m r ∧ Costs g d v := by
  obtain ⟨U,rfl,hU⟩ := of_core hu
  obtain ⟨A,ha,hc,he⟩ := enlarge h hr hd hd' U
  exact ⟨_,card_le_card ha,hc,costs hd' hU he⟩

end Ramsey.Near
