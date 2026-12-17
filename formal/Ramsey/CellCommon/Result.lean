module
public import Ramsey.CellCommon.Fixed
public import Ramsey.CellCommon.Relabel

/-! # Simultaneous common-neighbour control and the row estimates -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellCommon
open BinaryRamsey CellDag

variable {m : ℕ}

def TooMany (c : Bool) (g : RG m) : Prop :=
  ∃ T : Finset (Vert m), T.card = roots m ∧ 2^(largeWidth m) < (common g c T).card

theorem colour_bound (hm : 64 ≤ m) (c : Bool) :
    (𝔼 g : RG m, flag (TooMany c g)) ≤ (1/2:ℝ)^m := by
  let P := fun (T : {T : Finset (Vert m) // T.card = roots m}) (g : RG m) =>
    2^(largeWidth m) < (common g c T.val).card
  refine le_trans ?_ (absorb_power (root_sets_le m))
  apply flag_union_bound _ P
  · rintro g ⟨T,hT,hc⟩
    exact ⟨⟨T,hT⟩,hc⟩
  · exact fun T => fixed_set hm c T.val T.property

theorem common_rows_bound (hm : 64 ≤ m) :
    (𝔼 g : RG m, flag (¬CommonRows g)) ≤ 2 * (1/2:ℝ)^m := by
  rw [← show (Fintype.card Bool:ℝ) = 2 by simp]
  apply flag_union_bound _ TooMany _ (colour_bound hm)
  intro g h
  by_contra hn
  exact h (fun c T hT => le_of_not_gt fun hc => hn ⟨c,T,hT,hc⟩)

theorem finite (hm : 64 ≤ m) :
    (𝔼 G : SimpleGraph (Vert m), flag (Fails CommonRows G)) ≤ 2 * (1/2:ℝ)^m := by
  rw [← expect_simple]
  refine le_trans ?_ (common_rows_bound hm)
  exact expect_le_expect fun _ _ => flag_mono (fun h hc => h (all_relabellings hc))

theorem result : CommonGoal := by
  filter_upwards [eventually_ge_atTop 64] with _ h
  exact finite h

theorem assemble (h : SingleGoal) : RowsGoal := assemble_with result h

end Ramsey.CellCommon
