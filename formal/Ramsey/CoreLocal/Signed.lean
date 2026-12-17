module
public import Ramsey.CoreLocal.Iteration
public import Ramsey.CoreLocal.Replacement

/-! # Signed observables and the lost mass of the partial law -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V] {W : Table I V} {T : Finset I}
  {x : I → V} {p : I → V → ℝ} {w f : (I → V) → ℝ} {k A η D κ : ℝ}

/-- Shift the test into the unit interval. The constant test contributes
the initial pair mass on the reference side and the true surviving mass
on the sampling side. -/
theorem shift_bound (hW : CoreFlow.Matrix W) (hk : 0 ≤ k) (ha : 1 ≤ A)
    (hη : 0 ≤ η) (hD : 0 ≤ D) (hc : CutAll W k η D) (hflow : Flow W k A univ x p w)
    (hm : 1-κ ≤ ∑ z, w z) (ht : T.card ≤ 4) (hl : On T f) (hf : ∀ z, |f z| ≤ 1) :
    observe w f ≤ growth (Fintype.card I) A *
      (independent p (fun z => pairs W T z * f z) + 1 +
        (8192 * Fintype.card I + 24576) * (η+D*k)) - (1-κ) := by
  let g := fun z => (f z + 1) / 2
  have hgl : On T g := fun u v h => by simp only [g, hl u v h]
  have hg (z) : 0 ≤ g z := by unfold g; linarith only [(abs_le.mp (hf z)).1]
  have hg' (z) : g z ≤ 1 := by unfold g; linarith only [(abs_le.mp (hf z)).2]
  have hs := marginal hW hk ha hη hD hc hflow T ht g hgl hg hg'
  have hobs : observe w g = (observe w f + ∑ z, w z)/2 := by
    unfold observe
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun z _ => by unfold g; ring
  have hprod : independent p (fun z => pairs W T z * g z) =
      (independent p (fun z => pairs W T z * f z) + independent p (pairs W T))/2 := by
    unfold independent
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun z _ => by unfold g; ring
  rw [hobs, hprod] at hs
  have hp := pairs_mass (fun i => hflow.atom i (mem_univ i)) hW hc (by positivity) ht
  have hgrow := zero_le_one.trans (growth_ge (Fintype.card I) ha)
  linarith only [hs, hm, mul_le_mul_of_nonneg_left hp hgrow]

private theorem compare_above (hW : CoreFlow.Matrix W) (hk : 0 ≤ k) (ha : 1 ≤ A)
    (hη : 0 ≤ η) (hD : 0 ≤ D) (hc : CutAll W k η D) (hflow : Flow W k A univ x p w)
    (hm : 1-κ ≤ ∑ z, w z) (ht : T.card ≤ 4) (hl : On T f) (hf : ∀ z, |f z| ≤ 1) :
    observe w f - independent p (fun z => pairs W T z * f z) ≤
      κ + 65*(growth (Fintype.card I) A - 1) +
        growth (Fintype.card I) A * ((8192 * Fintype.card I + 24576) * (η + D*k)) := by
  have hp := productLaw_of_dist (fun i => hflow.atom i (mem_univ i))
  have hlim : independent p (fun z => pairs W T z * f z) ≤ 64 := by
    exact hp.mean fun z =>
      (mul_le_of_le_one_right (pairs_nonneg hW _ _) (abs_le.mp (hf z)).2).trans (pairs_le hW ht _)
  have h := shift_bound hW hk ha hη hD hc hflow hm ht hl hf
  have hg := sub_nonneg.mpr (growth_ge (Fintype.card I) ha)
  linarith only [h, mul_le_mul_of_nonneg_left hlim hg]

theorem signed : SignedGoal := by
  intro I V _ _ W k A η D κ x p w hW hk ha hη hD hc hflow hm T ht f hl hf
  apply abs_le'.mpr
  refine ⟨compare_above hW hk ha hη hD hc hflow hm ht hl hf, ?_⟩
  have hl' : On T (fun z => -f z) := fun u v h => congrArg Neg.neg (hl u v h)
  have hf' (z) : |-f z| ≤ 1 := by rw [abs_neg]; exact hf z
  have h := compare_above hW hk ha hη hD hc hflow hm ht hl' hf'
  simpa only [observe, independent, mul_neg, sum_neg_distrib, neg_sub, neg_sub_neg] using h

end Ramsey.CoreLocal
