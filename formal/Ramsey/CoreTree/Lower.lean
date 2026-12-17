module
public import Ramsey.CoreTree.Goal
public import Ramsey.Core.Joint
public import Ramsey.CellDag.Complete

/-! # Bounds for every degree in the same four models -/

@[expose] public section
noncomputable section
open BinaryRamsey
open scoped Classical
namespace Ramsey.CoreTree

theorem lower : LowerGoal := by
  intro m u g hu d n
  have hl := CellDag.lower hu
  refine ⟨?_,?_,hl d n,?_⟩
  · intro ht
    obtain ⟨l,hb,hp⟩ := ht.respc
    have h := hl d l hp
    omega
  · exact fun t => hl d n t.respc
  · intro π
    obtain ⟨hs,hc⟩ := (Core.ramsey_products (w := 2*m+1) (by omega) (by omega) hu).2 d n π
    exact ⟨by omega,hc⟩

end Ramsey.CoreTree
