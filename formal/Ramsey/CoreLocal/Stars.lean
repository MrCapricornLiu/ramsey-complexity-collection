module
public import Ramsey.CoreLocal.Cut
public import Ramsey.CoreLocal.Product
public import Ramsey.CoreLocal.Pairs

/-! # Controlling the multipliers of an outside sampling step -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V] {W : Table I V} {p : I → V → ℝ}
  {q : V → ℝ} {S T : Finset I} {i j : I} {k η D : ℝ}

private theorem one_edge (hW : CoreFlow.Matrix W) (hc : CutAll W k η D)
    (hp : ProductLaw p) (hq : Dist q k) (hdr : Dist (p j) k)
    (hs : S.card ≤ 4) (hj : j ∉ S) (hne : i ≠ j) :
    independent p (fun z => |deviation (W i j) q (star W S i z) (z j)|) ≤
      16 * (η+D*k) := by
  rw [resample_inside p j (hp.mass j)]
  refine hp.mean fun z => ?_
  have eq (v : V) : star W S i (Function.update z j v) = star W S i z :=
    funext fun _ => star_fixed hj z _ _
  simp_rw [Function.update_self, eq]
  exact cut_abs (hc i j hne) hq hdr (by norm_num)
    (fun y => (abs_of_nonneg (star_nonneg hW S i z y)).trans_le (star_le hW hs i z y))

/-- Telescope a star under the product distribution. Resampling its new
endpoint makes the multiplier of the other endpoints an admissible test. -/
theorem star_error (hW : CoreFlow.Matrix W) (hc : CutAll W k η D)
    (hp : ProductLaw p) (hq : Dist q k) (ht : T.card ≤ 4) (hi : i ∉ T)
    (hd : ∀ j ∈ T, Dist (p j) k) :
    independent p (fun z => |(∑ y, q y * star W T i z y) - 1|) ≤
      (T.card:ℝ) * 16 * (η+D*k) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [star, prod_empty, mul_one, hq.mass, sub_self, abs_zero, hp.const,
      card_empty, Nat.cast_zero, zero_mul, le_refl]
  | @insert j S hj ih =>
    have hs : S.card ≤ 4 := (card_le_card (subset_insert _ _)).trans ht
    have hi' : i ∉ S := fun h => hi (mem_insert_of_mem h)
    have hne : i ≠ j := fun h => hi (mem_insert.mpr (Or.inl h))
    have he (z : I → V) : (∑ y, q y * star W (insert j S) i z y) - 1 =
        deviation (W i j) q (star W S i z) (z j) + ((∑ y, q y * star W S i z y) - 1) := by
      rw [← add_sub_assoc]
      congr 1
      unfold deviation star
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [prod_insert hj, hW.symm j i]
      ring
    have he' := one_edge hW hc hp hq (hd j (mem_insert_self _ _)) hs hj hne
    have ht' := ih hs hi' fun l hl => hd l (mem_insert_of_mem hl)
    simp_rw [he]
    refine (hp.mono fun z => abs_add_le _ _).trans ?_
    rw [independent_add, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    exact (add_le_add he' ht').trans_eq (by ring)

/-- A nonnegative test of at most four coordinates, including up to six
internal weights, is bounded by 64. The outside star contributes only
an additive error in its expectation. -/
theorem star_step (hW : CoreFlow.Matrix W) (hc : CutAll W k η D)
    (hp : ProductLaw p) (hq : Dist q k) (ht : T.card ≤ 4) (hi : i ∉ T)
    (hd : ∀ j ∈ T, Dist (p j) k) (he : 0 ≤ η+D*k)
    {f : (I → V) → ℝ} (hf : ∀ z, 0 ≤ f z) (hf' : ∀ z, f z ≤ 64) :
    (∑ y, q y * independent p (fun z => star W T i z y * f z)) ≤
      independent p f + 4096 * (η+D*k) := by
  let g := fun z => ∑ y, q y * star W T i z y
  have heq : (∑ y, q y * independent p (fun z => star W T i z y * f z)) =
      independent p (fun z => g z * f z) := by
    unfold g
    simp only [sum_mul, mul_assoc]
    exact (independent_sum p q (fun y z => star W T i z y * f z)).symm
  have hb (z : I → V) : g z * f z ≤ f z + 64 * |g z - 1| := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (g z - 1)) (hf z)
    have h2 := mul_le_mul_of_nonneg_left (hf' z) (abs_nonneg (g z - 1))
    linarith only [h1, h2]
  rw [heq]
  refine (hp.mono hb).trans ?_
  rw [independent_add, independent_mul]
  refine add_le_add le_rfl ?_
  have hr := star_error hW hc hp hq ht hi hd
  have hn : (T.card : ℝ) ≤ 4 := by exact_mod_cast ht
  apply (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 64)).trans
  linarith only [mul_le_mul_of_nonneg_right hn he]

end Ramsey.CoreLocal
