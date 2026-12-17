module
public import Ramsey.ReserveJanson.MinimumGoal

/-! # First moment indexed by sets of vertices -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} {k : ℕ}

def listSet (s : {s : Finset V // s.card = k}) (i : Fin k) : V :=
  ((equivFinOfCardEq s.property).symm i).val

theorem listSet_inj (s : {s : Finset V // s.card = k}) : Injective (listSet s) :=
  Subtype.val_injective.comp (equivFinOfCardEq s.property).symm.injective

theorem list_mono [DecidableEq V] {g : BitsGraph V} {x : Fin k → V} {c : Bool}
    (h : MonoTuple g x c) : ∃ s : {s : Finset V // s.card = k}, MonoTuple g (listSet s) c := by
  let s : {s : Finset V // s.card = k} :=
    ⟨univ.image x, (card_image_of_injective univ h.1).trans (by simp)⟩
  refine ⟨s, listSet_inj s, ?_⟩
  intro i j hij
  have hs (a : Fin k) : listSet s a ∈ univ.image x :=
    ((equivFinOfCardEq s.property).symm a).property
  obtain ⟨u, _, hu⟩ := mem_image.mp (hs i)
  obtain ⟨v, _, hv⟩ := mem_image.mp (hs j)
  have huv : u ≠ v := fun e => hij (listSet_inj s (hu.symm.trans ((congrArg x e).trans hv)))
  rw [← hu, ← hv]
  exact h.2 u v huv

theorem unordered : UnorderedGoal := by
  intro V _ _ k
  let T := Bool × {s : Finset V // s.card = k}
  calc
    _ ≤ (Fintype.card T : ℝ) * ((2 : ℝ)⁻¹)^k.choose 2 := by
      apply flag_union_bound _ (fun t : T => fun g => MonoTuple g (listSet t.2) t.1)
      · rintro g ⟨x,c,h⟩
        obtain ⟨s, hs⟩ := list_mono h
        exact ⟨(c,s), hs⟩
      · intro t
        exact (monoTuple_mass (listSet t.2) (listSet_inj _) _).le
    _ = _ := by simp [T, Fintype.card_finset_len]

end Ramsey.ReserveJanson
