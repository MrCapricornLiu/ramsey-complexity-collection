module
public import Ramsey.CoreLocal.PriceCut

/-! # Total excess against any disjoint set of earlier positions -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} {W B U : Table I V} {H P : I → I → ℝ}

theorem mark_range (hw : Integral W B) (i j : I) (u v : V) :
    0 ≤ CoreFlow.mark W B i j u v ∧ CoreFlow.mark W B i j u v ≤ 2 := by
  rcases hw.cell i j u v with he|he|he <;> norm_num [CoreFlow.mark, he.1, he.2]

variable [Fintype V] {p : I → V → ℝ}

def early (W B : Table I V) (p : I → V → ℝ) (S : Finset I) (j : I) (v : V) : ℝ :=
  ∑ i ∈ S, ∑ u, p i u * CoreFlow.mark W B i j u v

theorem early_range (hw : Integral W B) (hp : ProductLaw p) (S : Finset I) (j : I) (v : V) :
    0 ≤ early W B p S j v ∧ early W B p S j v ≤ 2*S.card := by
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun u _ =>
      mul_nonneg (hp.nonneg i u) (mark_range hw _ _ _ _).1
  · have h (i : I) : (∑ u, p i u * CoreFlow.mark W B i j u v) ≤ 2 := by
      have h' := sum_le_sum (s := univ) fun u _ =>
        mul_le_mul_of_nonneg_left (mark_range hw i j u v).2 (hp.nonneg i u)
      rwa [← sum_mul, hp.mass, one_mul] at h'
    have h' := sum_le_sum (s := S) fun i _ => h i
    simpa only [early, sum_const, nsmul_eq_mul, mul_comm (S.card:ℝ)] using h'

private theorem early_decomp (hp : ProductLaw p) (hm : Marking W B H U)
    (hk : Kernel P) (S : Finset I) (j : I) (v : V) :
    early W B p S j v - load P S j =
      (∑ i ∈ S, ∑ u, p i u * U i j u v) +
      (∑ i ∈ S, ∑ u, p i u * (W i j u v - 1)) +
      ∑ i ∈ S, (H i j - P i j) := by
  simp only [early, load, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h (u : V) : CoreFlow.mark W B i j u v =
      U i j u v + (W i j u v - 1) + H i j := by
    unfold CoreFlow.mark
    linarith only [hm.identity i j u v]
  simp only [h, mul_add, sum_add_distrib, ← sum_mul, hp.mass, hk.symm j i]
  ring

variable [Fintype I] [Nonempty I] {k η D ξ ν : ℝ}

theorem early_cut (hw : Integral W B) (hm : Marking W B H U) (hk : Kernel P)
    (hp : ∀ i, Dist (p i) k) (hc : CutAll W k η D) (he : 0 ≤ η+D*k)
    (hξ : 0 ≤ ξ) (hU : mixedC4 p U ≤ ξ^4)
    (hP : ∀ S, |mass H S - mass P S| ≤ ν*(Fintype.card I : ℝ)^2)
    {S T : Finset I} (hd : Disjoint S T) (R : I → Finset V) :
    (∑ j ∈ T, ∑ v ∈ R j, p j v * (early W B p S j v - load P S j)) ≤
      (ξ+(η+D*k)+3*ν)*(Fintype.card I : ℝ)^2 := by
  have hq := productLaw_of_dist hp
  have h1 := residual_cut hq hw.wt hm hξ hU S T R
  have h2 := multiplier_cut hp hc he hd R
  have h3 := price_cut hq hm.target hk hP hd R
  simp only [early_decomp hq hm hk, mul_add, sum_add_distrib]
  linarith only [h1,h2,h3]

end Ramsey.CoreLocal
