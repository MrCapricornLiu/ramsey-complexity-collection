module
public import Ramsey.Implant.NoWaste
public import Ramsey.Implant.PriceSolution
public import Ramsey.Implant.Solution

/-! # All graphs at the minimum distance give the same field test -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g h : RG m} {A : Finset (Vert b)}


theorem nearest_of (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a)
    (hm : m = 8*b) (hp : Injective p) (hi : i ∉ J)
    (hj : J.card+1 = b/8) (hne : J.Nonempty)
    (hg : ¬ RamseyBad (Fin (23*b)) g)
    (hr : uniform (induced (embedLabel e p) g) z (colors (induced (embedLabel e p) g) J z))
    (ho : optimal (embedLabel e p) i J z g h A) :
    (∀ x y, edge g x y ≠ edge h x y → CanEdit (embedLabel e p) i J z x y) ∧
      (¬ RamseyBad (Positions m) h) ∧
      (∀ (F : Type) [Field F], Tested F e p h ↔ Spectrum.Determines (rm F (b/32)) (A : Set (Vert b))) := by
  let P := embedLabel e p
  have hP := embed_inj e p hp
  have hs := ho.locality hP hi hne
  refine ⟨hs,preserved hm e p i J hj z hs hg,?_⟩
  intro F _
  change Through (rm F (b/32)) (induced P h) (b/8) ↔ _
  rw [← hj]
  have h₀ : ready (rm F (b/32)) (induced P g) z (colors (induced P g) J z) (J.card+1) := by
    rw [hj]
    exact hr F
  apply exact_test (ho.same hP hi hne) h₀ hi _ ho.1.2 (ho.pattern hP hi hne)
  intro j hj' l hl hne'
  exact ho.1.1.2 ⟨j,hj'⟩ ⟨l,hl⟩ (fun he => hne' (congrArg Subtype.val he))

theorem nearest_solution : NearestGoal := by
  intro m a b hb hm e p hp i J hi hj z P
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
    hn (fun _ _ h₁ h₂ => nearest_of e p hm hp hi hj (card_pos.mp (by omega)) h hu ⟨h₁,h₂⟩)

end Ramsey.Implant
