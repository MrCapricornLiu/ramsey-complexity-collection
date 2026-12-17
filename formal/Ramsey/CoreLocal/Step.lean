module
public import Ramsey.CoreLocal.Stages
public import Ramsey.CoreLocal.Stars

/-! # One step of the local expectation estimate -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V] {W : Table I V} {P p q : I → V → ℝ}
  {T U : Finset I} {x : I → V} {i : I} {k A η D : ℝ} {f : (I → V) → ℝ}

private theorem density_dominated (hP : ProductLaw P) (hW : CoreFlow.Matrix W)
    (hp : ∀ j ∈ U, Dist (p j) k) (hq : ∀ j ∈ U, Dist (q j) k)
    (ht : U.card ≤ 4) (ha : 1 ≤ A) (y : V)
    (dom : ∀ j ∈ U, ∀ v, q j v ≤ A*(p j v * W j i v y)) (z : I → V) :
    density (stage P T U x q) z ≤
      A^4 * (density (stage P T U x p) z * star W U i z y) := by
  let b := fun j => if j ∈ U then A * W j i (z j) y else 1
  have hb (j) : stage P T U x q j (z j) ≤ stage P T U x p j (z j) * b j := by
    by_cases hj : j ∈ U
    · simp only [stage, b, ite_eq_left hj]
      exact (dom j hj _).trans_eq (by ring)
    · simp [stage, b, hj]
  have eq : (∏ j, b j) = A^U.card * star W U i z y := by
    unfold b star
    rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]
  calc
    _ ≤ ∏ j, stage P T U x p j (z j) * b j :=
      prod_le_prod₀ (fun j _ => (stage_dist hP hq T x).nonneg j _) (fun j _ => hb j)
    _ = A^U.card * (density (stage P T U x p) z * star W U i z y) := by
      rw [prod_mul_distrib, eq]
      unfold density
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha ht)
      (mul_nonneg ((stage_dist hP hp T x).pos z) (star_nonneg hW _ _ _ _))

theorem potential_dominated (hP : ProductLaw P) (hW : CoreFlow.Matrix W)
    (hp : ∀ j ∈ U, Dist (p j) k) (hq : ∀ j ∈ U.erase i, Dist (q j) k)
    (ht : U.card ≤ 4) (ha : 1 ≤ A) (hf : ∀ z, 0 ≤ f z) (y : V)
    (dom : ∀ j ∈ U.erase i, ∀ v, q j v ≤ A*(p j v * W j i v y)) :
    potential W P T f (U.erase i) (Function.update x i y) q ≤
      A^4 * extension W P T f U x p i y := by
  have hp' (j : I) (hj : j ∈ U.erase i) := hp j (mem_of_mem_erase hj)
  unfold potential extension independent
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hd := density_dominated (T := T) (x := Function.update x i y)
    hP hW hp' hq (card_erase_le.trans ht) ha y dom z
  exact (mul_le_mul_of_nonneg_right hd (mul_nonneg (pairs_nonneg hW _ z) (hf z))).trans_eq (by ring)

theorem sum_extension (hP : ProductLaw P) (hW : CoreFlow.Matrix W)
    (hp : ∀ j ∈ U, Dist (p j) k) (hi : Dist (p i) k) (hi' : i ∈ T ↔ i ∈ U)
    (ht : U.card ≤ 4) (hc : CutAll W k η D) (he : 0 ≤ η+D*k)
    (hf : ∀ z, 0 ≤ f z) (hf' : ∀ z, f z ≤ 1) :
    (∑ y, p i y * extension W P T f U x p i y) ≤ potential W P T f U x p + 4096*(η+D*k) := by
  have hs := stage_dist hP hp T x
  by_cases ht' : i ∈ T
  · have hiu := hi'.mp ht'
    simp_rw [extension_inside hW hiu ht' hi]
    unfold potential
    refine (le_of_eq ?_).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) he))
    symm
    rw [resample _ i (hs.mass i)]
    simp only [stage, ite_eq_left hiu]
  · have hiu : i ∉ U := mt hi'.mpr ht'
    have hd (j : I) (hj : j ∈ U) : Dist (stage P T U x p j) k := by
      have eq : stage P T U x p j = p j := by funext v; simp [stage, hj]
      rw [eq]
      exact hp j hj
    simp_rw [extension, stage_outside hiu ht', erase_eq_of_notMem hiu]
    refine star_step (f := fun z => pairs W U z * f z) hW hc hs hi ht hiu hd he ?_ ?_
    · exact fun z => mul_nonneg (pairs_nonneg hW _ _) (hf z)
    · exact fun z => (mul_le_of_le_one_right (pairs_nonneg hW _ _) (hf' z)).trans (pairs_le hW ht _)

end Ramsey.CoreLocal
