module
public import Ramsey.Triangular.Floor
public import Ramsey.Triangular.Colouring

/-! # A common choice of the constants -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

theorem assemble (hrank : RankGoal) (hw : WitnessGoal) (hc : LoadGoal) : Goal := by
  obtain ⟨D,hd,hb⟩ := hrank
  obtain ⟨B,hB,hw⟩ := hw D hd
  let A := 10000 * margin D ^ 2 + B
  have ha : 10000 * margin D ^ 2 ≤ A := by unfold A; linarith
  have hA : B ≤ A := by unfold A; linarith [sq_nonneg (margin D)]
  refine ⟨65*A,by linarith,?_⟩
  filter_upwards [hb,hw,hc,scale_all hd ha] with t ht hw hc hscale l hl
  let r := l - 2
  have hr : 1 ≤ r := by unfold r; omega
  have he : r+2 = l := by unfold r; omega
  let n := order t r A
  have hs : Scale t r n D A := hscale r hr
  have hp : ∃ P : Plan t r n, Admissible P := by
    rcases hr.eq_or_lt with h|h
    · have hm : Scale t 1 n D A := by rw [h]; exact hs
      have h' : ∃ P : Plan t 1 n, Admissible P := ⟨_,hm.single_valid ht⟩
      exact h ▸ h'
    · have hu : B*r*(bits t)^2 ≤ loss t r A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA
          (Nat.cast_nonneg _)) (sq_nonneg _)
      obtain ⟨P,hP⟩ := hw ht r n h hs.tnle hs.small_arg _ hu
      exact ⟨_,shieldPlan_valid hs ht h hP⟩
  obtain ⟨P,hp⟩ := hp
  have hf := hc r n hr hs.tnle hs.upper P hp
  obtain ⟨N,hN,havoids⟩ := from_finish he (by have := hs.tt; omega) hf
  exact ⟨N,(hs.final_scale he).trans hN,havoids⟩

end Ramsey.Triangular
