module
public import Ramsey.Redundant.Upper
public import Ramsey.Redundant.Unit

/-! # Product cost with a single extra clause -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {n w : ℕ}

theorem all_upper (hw : 2 ≤ w) :
    ∃ t ∈ Cost (family n) w, t ≤ Fintype.card (Idx n) + 2 := by
  let Z := ({H n + C n, low n} : Finset (Func (Var n)))
  have hc : C n ∈ span K (Core.inputs (family n)) := subset_span ⟨none,rfl⟩
  have hz : Tests Z (span K (Core.inputs (family n))) := by
    constructor
    · intro f hf
      simp only [Z,mem_insert,mem_singleton] at hf
      rcases hf with rfl | rfl
      · have ha : Core.inputs (base n) ⊆ Core.inputs (family n) := by
          rintro _ ⟨i,rfl⟩
          exact ⟨some i,rfl⟩
        exact Submodule.add_mem _ (span_mono ha (H_mem _)) hc
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) hc
      · exact Submodule.sum_mem _ fun i _ => subset_span ⟨some (.inl (.inl i)),rfl⟩
      exact subset_span ⟨some (.inr (.inl false)),rfl⟩
    intro x
    rcases cover_two x with he | he
    · exact ⟨_,mem_insert_self _ _,he⟩
    exact ⟨_,mem_insert_of_mem (mem_singleton_self _),he⟩
  have hl : ∃ g ∈ Z, ∀ f ∈ Z, f ≠ g → f ∈ V (Var n) w := by
    refine ⟨_,mem_insert_self _ _,?_⟩
    intro f hf hn
    have he := mem_singleton.mp ((mem_insert.mp hf).resolve_left hn)
    rw [he,low]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ =>
        of_two (σ:=Var n) (.inl true,true) (.inr i,false) hw
    · exact of_two (σ:=Var n) (.inl false,true) (.inl true,false) hw
    exact of_two (σ:=Var n) (.inl false,true) (.inl true,true) hw
  obtain ⟨t,ht,h⟩ := purchase (by omega) hz hl
  have hcard : Z.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  rw [Fintype.card_option] at h
  exact ⟨t,ht,by omega⟩

private theorem eq_cost {S : Set ℕ} {b : ℕ} (lo : ∀ {t}, t ∈ S → b ≤ t)
    (hi : ∃ t ∈ S, t ≤ b) : IsLeast S b := by
  obtain ⟨_,ht,hle⟩ := hi
  exact ⟨le_antisymm hle (lo ht) ▸ ht,fun _ => lo⟩

theorem binary_cost : BinaryGoal := by
  intro n hn
  let p : Fin n := ⟨0,by omega⟩
  let q : Fin n := ⟨1,by omega⟩
  have hne : p ≠ q := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have hu := unique p
  refine ⟨Idx n,inferInstance,base n,extra n,?_⟩
  dsimp only
  rw [← size]
  refine ⟨rfl,by simp [extra],hu,hu.least.1,hu.least.2,?_⟩
  intro w hw
  exact ⟨eq_cost (base_lower p) (base_upper hne hw),
    eq_cost (all_lower (by omega) p) (all_upper hw)⟩

theorem solution : UnitGoal ∧ BinaryGoal := ⟨unit_cost,binary_cost⟩

end Ramsey.Redundant
