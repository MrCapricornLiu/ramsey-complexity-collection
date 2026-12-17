module
public import Ramsey.CellLens.Global
public import Ramsey.CellLens.Product

/-! # Simultaneous interpolation before and after restriction -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellLens
open Parity CellTree CellDag CellRank


theorem exists_lens {m p : ℕ} (h : Volumes m) (S : Finset (Vert m))
    (hs : Density (CellDag.half m) (if p = 1 then 81 else 65) 100 S) :
    ∃ I, Lens S p I := by
  obtain ⟨J,hJ,hJfreq⟩ := cube_cover h.unary
  obtain ⟨H,hH,hHfreq⟩ := exact_cover hs
  refine ⟨combine S J H,combine_lens hJ hJfreq (fun i => (hH i).2) hHfreq ?_ ?_⟩
  · split <;> decide
  · unfold CellDag.rate
    split <;> decide

theorem result : LensGoal := by
  intro m _ h
  exact ⟨two_pieces h,fun _ _ S hs => exists_lens h S hs⟩

end Ramsey.CellLens
