module
public import Ramsey.Critical.Codimension

/-! # From covering functions to subspaces avoiding evaluation columns -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Point Space)

variable {σ ι : Type} {I : Space σ}

def ev (I : Space σ) (x : Point σ) : Dual K I :=
  (LinearMap.proj (R:=K) (φ:=fun _ : Point σ => K) x).comp I.subtype

/-- Transport a subspace under a linear coordinate change without changing its codimension. -/
theorem codim_map {V U : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (e : V ≃ₗ[K] U) (W : Submodule K V) :
    finrank K (U ⧸ W.map (e : V →ₗ[K] U)) = finrank K (V ⧸ W) := by
  have h := (W.map (e : V →ₗ[K] U)).finrank_quotient_add_finrank
  rw [← (e.submoduleMap W).finrank_eq,← e.finrank_eq] at h
  exact Nat.add_right_cancel (h.trans W.finrank_quotient_add_finrank.symm)

variable [Fintype σ]

theorem tests_to_avoid {T : Finset (Func σ)} (ht : Tests T I) :
    ∃ W : Submodule K (Dual K I), (∀ x, ev I x ∉ W) ∧
      finrank K (Dual K I ⧸ W) ≤ T.card := by
  let g : ↥T → I := fun f => ⟨f.val,ht.1 f.val f.property⟩
  let U := span K (Set.range g)
  refine ⟨U.dualAnnihilator,?_,?_⟩
  · intro x hx
    obtain ⟨f,hf,hfx⟩ := ht.2 x
    exact hfx ((mem_dualAnnihilator (ev I x)).mp hx _ (subset_span (Set.mem_range_self (⟨f,hf⟩ : T))))
  have h := U.dualAnnihilator.finrank_quotient_add_finrank
  rw [Subspace.dual_finrank_eq] at h
  rw [Nat.add_right_cancel (h.trans (Subspace.finrank_add_finrank_dualAnnihilator_eq U).symm)]
  exact (finrank_range_le_card (R:=K) g).trans (by simp)

theorem avoid_to_tests {W : Submodule K (Dual K I)} (h : ∀ x, ev I x ∉ W) :
    ∃ T : Finset (Func σ), Tests T I ∧ T.card ≤ finrank K (Dual K I ⧸ W) := by
  let U := W.dualCoannihilator
  let _ : Module.Free K U := Module.Free.of_divisionRing K U
  let b := Module.finBasis K U
  let g : Fin (finrank K U) → Func σ := fun i => (b i).val.val
  refine ⟨univ.image g,⟨?_,?_⟩,?_⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact (b i).val.property
  · intro x
    by_contra! hx
    have hz : (ev I x).comp U.subtype = 0 := by
      apply b.ext
      intro i
      exact hx _ (mem_image_of_mem g (mem_univ i))
    apply h x
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W)]
    exact (mem_dualAnnihilator _).mpr fun f hf => DFunLike.congr_fun hz (⟨f,hf⟩ : U)
  have hw := W.finrank_quotient_add_finrank
  rw [Subspace.dual_finrank_eq] at hw
  have he := Nat.add_right_cancel (hw.trans
    ((add_comm _ _).trans (Subspace.finrank_add_finrank_dualCoannihilator_eq W)).symm)
  rw [he]
  exact card_image_le.trans (by simp [U])

variable [Fintype ι]

theorem test_column (b : Basis ι K I) {s : ℕ} (ht : s ∈ TestNumbers I) :
    ∃ t ∈ ColumnNumbers b, t ≤ s := by
  obtain ⟨T,h,rfl⟩ := ht
  obtain ⟨W,hw,hn⟩ := tests_to_avoid h
  let e : Dual K I ≃ₗ[K] (ι → K) := (b.constr K).symm
  refine ⟨_,⟨W.map (e : Dual K I →ₗ[K] (ι → K)),?_,codim_map e W⟩,hn⟩
  intro x hx
  change e (ev I x) ∈ _ at hx
  exact hw x (by simpa using (mem_map_equiv W).mp hx)

theorem column_test (b : Basis ι K I) {s : ℕ} (hc : s ∈ ColumnNumbers b) :
    ∃ t ∈ TestNumbers I, t ≤ s := by
  obtain ⟨W,hw,rfl⟩ := hc
  let e : Dual K I ≃ₗ[K] (ι → K) := (b.constr K).symm
  let U := W.map (e.symm : (ι → K) →ₗ[K] Dual K I)
  have hu (x) : ev I x ∉ U := fun hx => hw x ((mem_map_equiv W).mp hx)
  obtain ⟨T,ht,hn⟩ := avoid_to_tests hu
  exact ⟨_,⟨T,ht,rfl⟩,hn.trans_eq (codim_map e.symm W)⟩

theorem column_solution : ColumnGoal := by
  intro σ _ I ι _ b n
  constructor
  · intro h
    have hl {s} (hs : s ∈ ColumnNumbers b) : n ≤ s := by
      obtain ⟨_,hx,hy⟩ := column_test b hs
      exact (h.2 hx).trans hy
    obtain ⟨_,hx,hy⟩ := test_column b h.1
    exact ⟨le_antisymm hy (hl hx) ▸ hx,fun _ hs => hl hs⟩
  intro h
  have hl {s} (hs : s ∈ TestNumbers I) : n ≤ s := by
    obtain ⟨_,hx,hy⟩ := test_column b hs
    exact (h.2 hx).trans hy
  obtain ⟨_,hx,hy⟩ := column_test b h.1
  exact ⟨le_antisymm hy (hl hx) ▸ hx,fun _ hs => hl hs⟩

theorem cover_solution : CoverGoal := by
  intro σ _ I hh
  have hz (x) : ev I x ∉ (⊥ : Submodule K (Dual K I)) := by
    obtain ⟨f,hf,he⟩ := hh x
    intro hx
    exact he (DFunLike.congr_fun (show ev I x = 0 from hx) (⟨f,hf⟩ : I))
  obtain ⟨T,ht,hn⟩ := avoid_to_tests hz
  have hle : T.card ≤ finrank K I := by
    have he := (⊥ : Submodule K (Dual K I)).finrank_quotient_add_finrank
    exact hn.trans (by simpa only [Subspace.dual_finrank_eq] using (Nat.le.intro he))
  have hT : T.card ∈ TestNumbers I := ⟨T,ht,rfl⟩
  have hn : (TestNumbers I).Nonempty := ⟨_,hT⟩
  obtain ⟨n,hs⟩ : ∃ n, IsLeast (TestNumbers I) n := ⟨_,hn.isLeast_natFind⟩
  refine ⟨n,?_,(hs.2 hT).trans hle,hs,fun ι _ b => (column_solution σ I ι b n).mp hs⟩
  obtain ⟨S,hS,he⟩ := hs.1
  obtain ⟨f,hf,_⟩ := hS.2 (fun _ => false)
  rw [← he]
  exact card_pos.mpr ⟨f,hf⟩

end Ramsey.Critical
