module
public import Ramsey.Implant.Replace
public import Ramsey.Implant.Probability

/-! # A fixed edit support realizes all interpolation tests on Ramsey graphs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {m a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a)
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g : RG m}


theorem realizes_of (hm : m = 8*b) (hp : Injective p)
    (hi : i ∉ J) (hj : J.card + 1 = b/8) (hne : J.Nonempty)
    (hg : ¬ RamseyBad (Fin (23*b)) g)
    (hr : uniform (induced (embedLabel e p) g) z (colors (induced (embedLabel e p) g) J z)) :
    Realizes e p i J z g := by
  let P := embedLabel e p
  have hP := embed_inj e p hp
  obtain ⟨j,hj'⟩ := hne
  intro A
  let h := replace P i j J z A g
  have hq : induced P h = edit A (induced P g) i j J z := replaced P i j J z A g hP
  have hs := allowed P i j J z A g
  refine ⟨h,hs,preserved hm e p i J hj z hs hg,⟨?_,?_⟩,?_,?_⟩
  · intro u v huv
    have he : (u.val,z) = (v.val,z) := hP huv
    exact Subtype.ext (congrArg Prod.fst he)
  · intro u v huv
    change edge (induced P h) (u,z) (v,z) = true
    rw [hq]
    exact edit_complete _ _ _ _ _ _ _ u.2 _ v.2 (fun he => huv (Subtype.ext he))
  · intro x
    change links (induced P h) J z i x ↔ x ∈ A
    rw [hq]
    exact edit_link _ _ hi hj' _ _
  · intro F _
    change Through (rm F (b/32)) (induced P h) (b/8) ↔ _
    rw [hq,← hj]
    have h' : ready (rm F (b/32)) (induced P g) z (colors (induced P g) J z) (J.card+1) := by
      rw [hj]
      exact hr F
    exact instantiated A hi hj' h'

theorem solution : Goal := by
  intro m a b hb hm e p hp i J hi hj z
  have h₁ := small hb hm
  have hk : Fintype.card (Positions m) ≤ b^2 := by
    simp only [Positions,Fintype.card_fin,hm]; nlinarith
  have h₂ : (𝔼 g : RG m, flag (¬uniform (induced (embedLabel e p) g) z
      (colors (induced (embedLabel e p) g) J z))) ≤ (1/2:ℝ)^m := by
    refine le_trans (le_of_eq ?_) ((all_bound (by omega) hk hj z).trans (le_of_eq ?_))
    · exact expect_restrictGraph _ (embed_inj e p hp) (fun w => flag (¬uniform w z (colors w J z)))
    · rw [← hm]
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [←expect_add_distrib]
  apply expect_le_expect
  intro g _
  by_cases h : RamseyBad (Fin (23*b)) g
  · simp only [flag,h,↓reduceIte]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad _ _) = 0 from ite_eq_right h,zero_add]
  exact flag_mono fun hn hu =>
    hn (realizes_of e p hm hp hi hj (card_pos.mp (by omega)) h hu)

end Ramsey.Implant
