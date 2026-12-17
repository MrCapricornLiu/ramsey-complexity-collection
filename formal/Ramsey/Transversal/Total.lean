module
public import Ramsey.Transversal.Cutoff
public import Ramsey.Transversal.Step

/-! # Small total cost permits a solution -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

open Filter

theorem total_of_all (peel' : PeelGoal) (round' : RoundGoal) (scales' : ScaleGoal) :
    TotalGoal := by
  intro C hC h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  have hc0 := hC.trans_lt hc
  obtain ⟨p, hp⟩ := Trim.cutoff hC hc hc'
  filter_upwards [hp,scales' p c hc0 hc',ScalesProof.range_bounds p 1
    (by norm_num : (0:ℝ) < 1)] with m hcut hg hm
  obtain ⟨M,hbudget,hM⟩ := hcut
  obtain ⟨hm,hl⟩ := hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  intro V _ hv
  refine le_trans (expect_le_expect fun g _ => ?_) (hg V hv)
  by_cases he : ∀ r : ℕ, 1 ≤ r → r ≤ m → m ≤ p*r → scaleGood g m r c
  swap
  · apply le_trans (flag_box _).2
    simp [flag,he]
  have hs (I : Type) [Fintype I] [Nonempty I] (hk : Fintype.card I ≤ 3*m)
      (D : I → I → V → V → Prop) (ha : Admissible g D)
      (hu : expense (weight D) univ ≤ 2*C*m^2) : ∃ x, Solution D x := by
    have h₁ : ∀ i j, weight D i j = weight D j i := by
      intro i j
      by_cases h : i = j
      · subst j; rfl
      simp only [weight,ite_eq_right h,ite_eq_right (Ne.symm h),flip_density ha.1 i j]
    have h₂ : ∀ i j, 0 ≤ weight D i j := by
      intro i j
      rw [weight]
      split
      · exact le_rfl
      exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => (flag_box _).1
    obtain ⟨S,ht,hcost⟩ := peel' (M := M) hc0.le (fun i => by simp [weight]) h₁ h₂
      (hu.trans (by linarith only [hbudget]))
    obtain ⟨r,hr,hr',hpr,hgap⟩ := hM (erased S) ht
    have sg := he r hr' (by omega) hpr
    obtain ⟨K,δ,Q⟩ := Trim.standard hm hv ha sg hr hk
    have hk' : (Fintype.card I:ℝ) ≤ 3*m := by exact_mod_cast hk
    apply Q.close round' ha sg le_rfl (by positivity) hk _ hcost
    · have hh : Fintype.card I * (5 * (1 / (100 * (m:ℝ)))) ≤ 1 := by
        apply (mul_le_mul_of_nonneg_right hk' (by positivity)).trans
        field_simp
        linarith
      linarith only [hgap,hh]
    exact hk'.trans (Trim.capacity hm (by simpa using (hl r hpr).2.2))
  simp only [flag,ite_eq_right (not_not.mpr he),ite_eq_right (not_not.mpr hs),le_refl]

end Ramsey.Transversal
