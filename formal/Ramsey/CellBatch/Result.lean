module
public import Ramsey.CellBatch.Groups
public import Ramsey.CellBatch.Star

/-! # The shared leaf layer -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBatch
open CellDag BinaryRamsey Local Local.Search
open Parity (K V Func)

variable {m n : ℕ} {g : RG m} {χ : Point m → Fin 3} {W : Finset (Near.Idx m)}

/-- A cover guarantees at least one nonempty group. Its row also witnesses
storage of every empty group, without allocating a vacuous input. -/
theorem stored_all (hW : Near.Covers g W) (L : Rows g n)
    (hL : ∀ a ∈ (univ : Finset (Key m)), (groupAt W χ a).Nonempty →
      Stored L (region g a.1 (groupAt W χ a))) (a : Key m) :
    Stored L (region g a.1 (groupAt W χ a)) := by
  by_cases hn : (groupAt W χ a).Nonempty
  · exact hL a (mem_univ _) hn
  obtain ⟨t,ht,_⟩ := hW (fun _ => false)
  have hn' : (groupAt W χ (key χ t)).Nonempty := ⟨t.2,mem_group.mpr ⟨ht,rfl⟩⟩
  obtain ⟨D,hD,_⟩ := hL _ (mem_univ _) hn'
  exact ⟨D,hD,fun x hx => (hn ⟨_,hx.1⟩).elim⟩

theorem result : BatchGoal := by
  intro m hm hv g U hu R
  obtain ⟨χ,hχ⟩ := three hv
  let W := completed U R
  have hW : Near.Covers g W := by
    intro x
    obtain ⟨t,ht,hh⟩ := hu x
    exact ⟨t,mem_union_left _ ht,hh⟩
  obtain ⟨k,L,hL,hk⟩ := store_all hm hχ W g univ
  let H (i : Pairs m) (j : Fin 3) (z : Point m) (c : Bool) :=
    z ∈ groupAt W χ (i,j) ∧ Bad g c z
  refine ⟨k,L,H,?_,fun i j => stored_all hW L hL (i,j),?_,?_⟩
  · calc
      k ≤ 2 * W.card := hk.trans (Nat.mul_le_mul_left _ (total_card W χ univ))
      _ ≤ 2 * (U.card + R.card*(3*m)*(2^m)^2) := Nat.mul_le_mul_left _ (completed_le U R)
      _ = _ := by rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
  · intro x
    obtain ⟨⟨i,z⟩,ht,hz,hb⟩ := hW x
    change readPair i x = z at hz
    subst z
    exact ⟨i,_,mem_group.mpr ⟨ht,rfl⟩,hb⟩
  · intro i hi z c hb
    exact ⟨χ z,mem_group.mpr ⟨mem_completed U i hi z,rfl⟩,hb⟩

end Ramsey.CellBatch
