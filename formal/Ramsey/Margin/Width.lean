module
public import Ramsey.Margin.Edits
public import Ramsey.Margin.Probability
public import Ramsey.Margin.Transfer

/-! # The exact field test persists throughout a neighbourhood of the optimal cost -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
set_option synthInstance.maxSize 1024
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g h : RG m} {A : Finset (Vert b)}


def holds (P : Positions m → Vert b → Vert m) (J : Finset (Positions m)) (z : Vert b)
    (g : RG m) : Prop := uniform (induced P g) z (colors (induced P g) J z)

theorem congr (P : Positions m → Vert b → Vert m) (J : Finset (Positions m)) (z : Vert b)
    (g h : RG m) (he : simple g = simple h) (hg : holds P J z g) : holds P J z h := by
  have ha (x y) : edge g x y = edge h x y := by
    apply Bool.eq_iff_iff.mpr
    rw [← simple_adj,← simple_adj,he]
  have hc : colors (induced P h) J z = colors (induced P g) J z := by
    funext i x j
    exact (ha _ _).symm
  unfold holds
  rw [hc]
  exact fun F _ => ready_of_same (fun _ _ _ _ _ _ => ha _ _) (hg F)

theorem width_solution : WidthGoal := by
  intro m a b n hb hm hn e p hp i J hi hj z P
  have hP : Injective (uncurry P) := embed_inj e p hp
  have hk : Fintype.card (Positions m) ≤ b^2 := by
    simp only [Positions,Fintype.card_fin,hm]; nlinarith
  have hu : (𝔼 g : RG m, flag (¬ holds P J z g)) ≤ Real.exp (-(Scale.exponent b / 4)) := by
    refine le_trans (le_of_eq ?_) (all_bound (by omega) hk hj z)
    exact expect_restrictGraph _ hP (fun w => flag (¬uniform w z (colors w J z)))
  refine le_trans ?_ (transfer hm hn _ (congr P J z) hu)
  refine expect_le_expect fun g _ => flag_mono fun hf hu' => hf ?_
  intro A h hh hc F _
  have h₀ := hu' _ (refund hP hi (card_pos.mp (by omega)) hh hc)
  change Through (rm F (b/32)) (induced P h) (b/8) ↔ _
  rw [← hj]
  apply exact_test (ordinary_edges hP) (h₀ F) hi _ hh.2 (link hP hh)
  intro j hj' l hl hne
  exact hh.1.2 ⟨j,hj'⟩ ⟨l,hl⟩ (fun he => hne (congrArg Subtype.val he))

end Ramsey.Margin
