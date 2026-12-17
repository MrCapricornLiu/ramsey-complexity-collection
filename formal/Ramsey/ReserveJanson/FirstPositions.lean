module
public import Ramsey.ReserveJanson.Index

/-! # A cover using only the first 2m positions -/

@[expose] public section
noncomputable section
open Finset Function BinaryRamsey
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {m k : ℕ}

def firstIndex (h : k ≤ 3*m) :
    PricePair k × Vertex m × Vertex m ↪ ClauseIndex m where
  toFun t :=
    (⟨(Fin.castLE h t.1.1.1, Fin.castLE h t.1.1.2),
      (Fin.castLE_lt_castLE_iff h).mpr t.1.property⟩, t.2)
  inj' := by
    rintro ⟨⟨⟨i,j⟩,hij⟩,a⟩ ⟨⟨⟨u,v⟩,huv⟩,b⟩ he
    obtain ⟨hp,hn⟩ := Prod.mk.inj he
    obtain ⟨hi,hj⟩ := Prod.mk.inj (congrArg Subtype.val hp)
    exact Prod.ext (Subtype.ext (Prod.ext ((Fin.castLE_injective h) hi)
      ((Fin.castLE_injective h) hj))) hn

def firstFamily (h : k ≤ 3*m) : Finset (ClauseIndex m) := univ.map (firstIndex h)

theorem first_card (h : k ≤ 3*m) :
    (firstFamily h).card = k.choose 2 * (2^m)^2 := by
  rw [firstFamily, card_map, card_univ, Fintype.card_prod, Fintype.card_prod]
  unfold PricePair
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt]
  simp [Vertex, sq]

theorem first_cover {g : RG m} (h : k ≤ 3*m) (hg : ¬ RamseyBad (Fin k) g) :
    AllAssignments g (firstFamily h) := by
  intro c x
  let y := x ∘ Fin.castLE h
  by_contra! hn
  have pair (i j : Fin k) (hij : i < j) :
      y i ≠ y j ∧ edge g (y i) (y j) = c := by
    let t : PricePair k × Vertex m × Vertex m := (⟨(i,j),hij⟩, y i, y j)
    have hh : ¬ (y i = y j ∨ edge g (y i) (y j) ≠ c) := fun ht =>
      hn _ (mem_map_of_mem (firstIndex h) (mem_univ t)) ⟨rfl,rfl,ht⟩
    exact ⟨fun h' => hh (.inl h'), by_contra fun h' => hh (.inr h')⟩
  apply hg
  refine ⟨y, c, ?_, ?_⟩
  · intro i j he
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact (pair i j hlt).1 he
    · exact (pair j i hlt).1 he.symm
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact (pair i j hlt).2
    · rw [edge, Bool.xor_comm]
      exact (pair j i hlt).2

theorem index_upper : IndexUpperGoal := by
  intro m g h
  have hk : 2*m ≤ 3*m := by omega
  exact in_core_iff.mpr ⟨firstFamily hk, first_card hk, first_cover hk h⟩

end Ramsey.ReserveJanson
