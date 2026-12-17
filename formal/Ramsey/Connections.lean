module
public import Ramsey.Critical.Cost
public import Ramsey.LowSupport
public import Ramsey.Article

/-! # Relating the input to homogeneous sets and the core bound to strict proofs -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset

namespace BinaryRamsey
open Ramsey

theorem unsat_iff_homogeneous_free {m : ℕ} (G : SimpleGraph (Vertex m)) :
    Unsat G ↔ G.CliqueFree (3*m) ∧ G.IndepSetFree (3*m) := by
  obtain ⟨g,rfl⟩ := representative G
  rw [Parity.no_homogeneous_iff]
  refine ⟨?_,unsat_of_not_bad (Equiv.refl _) g⟩
  rintro hu ⟨x,y,hx,hy⟩
  let a : Assignment m := fun t => t.elim y (fun p => x p.1 p.2)
  apply hu
  refine ⟨a,?_⟩
  rintro _ ⟨i,j,hij,u,v,rfl⟩
  by_contra hn
  obtain ⟨rfl,rfl,he⟩ := (sat_clause _ _ _ _ _ _).mp hn
  exact he.elim (hx.ne hij.ne) (fun h => h (hy i j hij.ne))

end BinaryRamsey

namespace Ramsey.Critical
open Parity (K Func)

/-- At full input width one can use the smaller of the two test budgets. -/
theorem core_count {σ I : Type} [Fintype σ] {B : I → Finset (σ × Bool)} {u w : ℕ}
    (hu : IsLeast (Core.coreSizes B) u) (hd : ∀ i, (B i).card ≤ w) :
    ∃ t ∈ Counts (Core.inputs B) w,
      t ≤ u + min u (Fintype.card σ)/2 ∧ t ≤ 2*u-1 := by
  obtain ⟨U,he,hU⟩ := hu.1
  push Not at hU
  let Y := U.image (failure ∘ B)
  have hy : (↑Y : Set _) ⊆ Core.inputs B := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact ⟨i,rfl⟩
  have hz : Tests Y (span K (↑Y : Set (Func σ))) := by
    refine ⟨fun _ hf => subset_span hf,fun x => ?_⟩
    obtain ⟨i,hi,hx⟩ := hU x
    exact ⟨_,mem_image_of_mem (failure ∘ B) hi,(failure_iff _ _).mpr hx⟩
  have hc : Y.card ≤ u := card_image_le.trans he.le
  obtain ⟨t,ht,h⟩ := upper (small_inputs hd)
    (show _ ∈ Prices (Core.inputs B) from ⟨Y,Y,hy,hz,rfl⟩)
  have hr : finrank K (span K (↑Y : Set (Func σ))) ≤ Y.card := finrank_span_finset_le_card (R:=K) Y
  obtain ⟨i,hi,_⟩ := hU (fun _ => false)
  have hn := card_pos.mpr ⟨i,hi⟩
  by_cases hw : u ≤ Fintype.card σ
  · rw [min_eq_left hw]
    exact ⟨t,ht,by omega,by omega⟩
  rw [min_eq_right (by omega : Fintype.card σ ≤ u)]
  obtain ⟨s,hs,hs'⟩ := short σ I B u w hu hd
  exact ⟨s,hs,by omega,by omega⟩

end Ramsey.Critical
