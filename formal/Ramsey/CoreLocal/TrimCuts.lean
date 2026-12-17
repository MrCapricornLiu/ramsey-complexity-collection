module
public import Ramsey.CoreLocal.TrimGoal
public import Ramsey.CoreLocal.Four
public import Ramsey.CoreLocal.CycleEdges

/-! # Cut estimates for the initial law on position-label pairs -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition

variable {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
  {W B U : Table I V} {H : I → I → ℝ} {p : I → V → ℝ} {ξ k η D : ℝ}

theorem ProductLaw.mixed_mass (hp : ProductLaw p) : (∑ x, mixedWeight p x) = 1 := by
  simpa only [mul_one, hp.mass, Fintype.expect_const] using
    sum_mixed p (fun _ => 1)

theorem ProductLaw.mixed_cut (hp : ProductLaw p) (hu : ∀ i j u v, U i j u v = U j i v u)
    (hξ : 0 ≤ ξ) (hc : mixedC4 p U ≤ ξ^4) :
    CutBound (mixedWeight p) (mixedKernel U) ξ := by
  have hn (x : I × V) : 0 ≤ mixedWeight p x :=
    div_nonneg (hp.nonneg _ _) (Nat.cast_nonneg _)
  have hs (x y : I × V) : mixedKernel U x y = mixedKernel U y x := hu _ _ _ _
  intro S T
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hξ
  exact (cut_of_four hn hp.mixed_mass hs S T).trans ((mixed p U).le.trans hc)

theorem residual_cut (hp : ProductLaw p) (hw : CoreFlow.Matrix W) (hm : Marking W B H U)
    (hξ : 0 ≤ ξ) (hc : mixedC4 p U ≤ ξ^4) (S T : Finset I) (R : I → Finset V) :
    (∑ j ∈ T, ∑ v ∈ R j, p j v * ∑ i ∈ S, ∑ u, p i u * U i j u v)
      ≤ ξ*(Fintype.card I : ℝ)^2 := by
  let X := S ×ˢ (univ : Finset V)
  let Y := (T ×ˢ (univ : Finset V)).filter fun x => x.2 ∈ R x.1
  have hs := hm.residual_symm hw
  have h := (abs_le.mp (hp.mixed_cut hs hξ hc Y X)).2
  rw [← div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  simp only [rectangle, Y, X, sum_filter, sum_product, sum_ite_mem, univ_inter, mixedWeight,
    mixedKernel, mul_sum, sum_div]
  refine sum_congr rfl fun j _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  rw [hs i j u v]
  ring

omit [Nonempty I] in
theorem multiplier_cut (hp : ∀ i, Dist (p i) k) (hc : CutAll W k η D)
    (he : 0 ≤ η+D*k) {S T : Finset I} (hd : Disjoint S T) (R : I → Finset V) :
    (∑ j ∈ T, ∑ v ∈ R j, p j v * ∑ i ∈ S, ∑ u, p i u * (W i j u v - 1))
      ≤ (η+D*k)*(Fintype.card I : ℝ)^2 := by
  calc
    _ ≤ ∑ _j ∈ T, ∑ _i ∈ S, (η+D*k) := by
      refine sum_le_sum fun j hj => ?_
      simp only [mul_sum (s := S)]
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      have hij : i ≠ j := fun h => disjoint_left.mp hd hi (h.symm ▸ hj)
      have h := (hc i j hij _ (hp i) (fun _ => 1) (by simp)).2 _ (hp j)
      simp only [deviation, mul_one] at h
      refine le_trans ?_ h
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (R j))
        (fun v _ _ => mul_nonneg ((hp j).nonneg v) (abs_nonneg _)))
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le_abs_self _) ((hp j).nonneg v)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      rw [← mul_assoc, mul_comm (η+D*k), sq]
      apply mul_le_mul_of_nonneg_right _ he
      gcongr <;> exact card_le_univ _

end Ramsey.CoreLocal
