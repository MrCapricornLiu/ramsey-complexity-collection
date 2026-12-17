module
public import Ramsey.CellBatch.Merge

/-! # Grouping by position pair and interpolation colour -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBatch
open CellDag BinaryRamsey Local Local.Search
open Parity (K V Func)

variable {m n : ℕ} {g : RG m} {χ : Point m → Fin 3}

abbrev Key (m : ℕ) := Pairs m × Fin 3

def key (χ : Point m → Fin 3) (t : Near.Idx m) : Key m := (t.1,χ t.2)

def groupAt (W : Finset (Near.Idx m)) (χ : Point m → Fin 3) (a : Key m) :
    Finset (Point m) :=
  (W.filter fun t => key χ t = a).image Prod.snd

theorem mem_group {W : Finset (Near.Idx m)} {a : Key m} {z : Point m} :
    z ∈ groupAt W χ a ↔ (a.1,z) ∈ W ∧ χ z = a.2 := by
  rw [groupAt,mem_image]
  constructor
  · rintro ⟨⟨i,w⟩,h,rfl⟩
    obtain ⟨hw,rfl⟩ := mem_filter.mp h
    exact ⟨hw,rfl⟩
  · rintro ⟨h,hz⟩
    exact ⟨(a.1,z),mem_filter.mpr ⟨h,Prod.ext rfl hz⟩,rfl⟩

/-- Each requested input index contributes to just one group. -/
theorem total_card (W : Finset (Near.Idx m)) (χ : Point m → Fin 3) (A : Finset (Key m)) :
    ∑ a ∈ A, (groupAt W χ a).card ≤ W.card := by
  calc
    _ ≤ ∑ a ∈ A, (W.filter fun t => key χ t = a).card :=
      sum_le_sum fun _ _ => card_image_le
    _ ≤ W.card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

theorem store_group (hm : 32 ≤ m) (hχ : Interpolates χ) (W : Finset (Near.Idx m))
    (L : Rows g n) (a : Key m) :
    ∃ (k : ℕ) (R : Rows g k), L.Extends R ∧
      ((groupAt W χ a).Nonempty → Stored R (region g a.1 (groupAt W χ a))) ∧
      k ≤ n + 2*(groupAt W χ a).card := by
  by_cases hn : (groupAt W χ a).Nonempty
  · have hs : ∀ w ∈ groupAt W χ a, χ w = a.2 := fun _ h => (mem_group.mp h).2
    obtain ⟨k,R,hR,hr,hk⟩ := block_rows hm hχ L a.1 hs hn
    exact ⟨k,R,hR,fun _ => hr,by omega⟩
  exact ⟨n,L,fun _ h => h,fun h => (hn h).elim,Nat.le_add_right _ _⟩

theorem store_all (hm : 32 ≤ m) (hχ : Interpolates χ) (W : Finset (Near.Idx m))
    (g : RG m) (A : Finset (Key m)) :
    ∃ (k : ℕ) (R : Rows g k),
      (∀ a ∈ A, (groupAt W χ a).Nonempty → Stored R (region g a.1 (groupAt W χ a))) ∧
      k ≤ 2 * ∑ a ∈ A, (groupAt W χ a).card := by
  induction A using Finset.induction_on with
  | empty =>
    let L : Rows g 0 := ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    exact ⟨0,L,by simp,Nat.zero_le _⟩
  | @insert a A ha ih =>
    obtain ⟨n,L,hl,hn⟩ := ih
    obtain ⟨k,R,hR,hr,hk⟩ := store_group hm hχ W L a
    refine ⟨k,R,?_,?_⟩
    · intro b hb h
      rcases mem_insert.mp hb with rfl | hb
      · exact hr h
      exact retain hR (hl b hb h)
    · rw [sum_insert ha]
      omega

end Ramsey.CellBatch
