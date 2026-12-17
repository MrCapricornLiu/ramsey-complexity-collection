module
public import Ramsey.CoreLocal.Reorder

/-! # A simultaneous restriction and ordering for the sampling process -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition
variable {I V : Type} [Fintype I] [Fintype V] {p : I → V → ℝ} {χ : ℝ}

private theorem exception_sets (hp : ProductLaw p) (R : I → Finset V) (hχ : 0 < χ)
    (hR : (∑ i, ∑ v ∈ R i, p i v) ≤ χ^2*Fintype.card I) :
    ∃ (Z : Finset I) (T : I → Finset V), (Z.card:ℝ) ≤ χ*Fintype.card I ∧
      (∀ i, 1-χ ≤ ∑ v ∈ T i, p i v) ∧
      (∀ i ∉ Z, ∀ v, 0 < restrict p T i v → v ∉ R i) := by
  let b (i : I) := ∑ v ∈ R i, p i v
  let Z := univ.filter fun i => χ < b i
  let T (i : I) := if i ∈ Z then univ else univ \ R i
  refine ⟨Z,T,?_,?_,?_⟩
  · have h := sum_le_sum (s := Z) fun i hi =>
      (show χ ≤ b i from (mem_filter.mp hi).2.le)
    rw [sum_const, nsmul_eq_mul] at h
    have ht := sum_le_sum_of_subset_of_nonneg (f := b) (subset_univ Z) fun i _ _ =>
      sum_nonneg fun v _ => hp.nonneg i v
    apply le_of_mul_le_mul_left _ hχ
    linarith only [h.trans (ht.trans hR)]
  · intro i
    by_cases hi : i ∈ Z
    · simp only [T, ite_eq_left hi, hp.mass]
      linarith
    · have h : b i ≤ χ := le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩))
      simp only [T, ite_eq_right hi, sum_sdiff_eq_sub (subset_univ (R i)), hp.mass]
      exact sub_le_sub_left h _
  · intro i hi v hv h
    simp [CorePartition.restrict, T, hi, h] at hv

theorem trimResult : TrimGoal := by
  intro I V _ _ _ W B U H P p π H₀ k η D z χ Δ ξ ν s hw hm hk h0 hH hη hD hc hp
    hU hP hπ hz hload hr
  have hr' := hr
  obtain ⟨_,hΔ,hχ,hhalf,_,_,_⟩ := hr'
  have hχ' : χ < 1 := by linarith only [hhalf]
  have hM : 0 ≤ z+Δ := add_nonneg hz (le_trans (by positivity) hΔ)
  have hk' : 0 ≤ k := h0.trans hH
  have hd (i : I) : Dist (p i) k :=
    ⟨(hp i).mass, (hp i).nonneg, fun v => ((hp i).atom v).trans hH⟩
  have hp' := productLaw_of_dist hp
  have htot := heavy_total hw hm hk hd hc (by positivity) hU hP hπ hload hr
  obtain ⟨Z,T,hZ,hT,hout⟩ := exception_sets hp' _ hχ htot
  have hdom := restrict_dom hp' hχ' hT
  have hdist := restrict_dist hp hχ' hT
  have hq := productLaw_of_dist hdist
  have hgood (j : I) (hj : j ∉ Z) (v : V) (hv : 0 < restrict p T j v) :
      initial W B p π j v ≤ z+Δ :=
    le_of_not_gt (fun h => hout j hj v hv (mem_filter.mpr ⟨mem_univ v,h⟩))
  obtain ⟨ρ,hρ,hstart⟩ := initial_reorder hw hq hχ.le hχ' hdom hM hπ hZ hgood
  exact ⟨T,ρ,hρ,order_injective hρ,hT,hdom,hdist,hstart,
    (restrict_cycles hp' hq hχ.le hχ' hdom hm.residual).trans (add_le_add hU le_rfl)⟩

end Ramsey.CoreLocal
