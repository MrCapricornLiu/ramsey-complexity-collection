module
public import Ramsey.CorePartition.RepGoal
public import Ramsey.CoreLocal.Four
public import Ramsey.CoreLocal.Draws

/-! # Elementary calculus for independent choices and weighted cycles -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V X : Type} [Fintype I] [Fintype V] {p : I → V → ℝ}

theorem independent_fin (p : I → V → ℝ) (s : Finset X) (f : X → (I → V) → ℝ) :
    independent p (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, independent p (f i) := by
  simp only [independent,mul_sum]
  rw [sum_comm]

theorem independent_expect [Fintype X] (p : I → V → ℝ) (f : X → (I → V) → ℝ) :
    independent p (fun z => 𝔼 i, f i z) = 𝔼 i, independent p (f i) := by
  simp only [independent,mul_expect,expect_sum_comm]

theorem independent_div (p : I → V → ℝ) (a : ℝ) (f : (I → V) → ℝ) :
    independent p (fun z => f z / a) = independent p f / a := by
  simp only [independent,← mul_div_assoc, sum_div]

theorem one_coordinate (hp : ProductLaw p) (i : I) (f : V → ℝ) :
    independent p (fun z => f (z i)) = ∑ a, p i a * f a := by
  rw [resample p i (hp.mass i)]
  simp only [Function.update_self,hp.const]

theorem two_coordinates (hp : ProductLaw p) {i j : I} (h : i ≠ j) (f : V → V → ℝ) :
    independent p (fun z => f (z i) (z j)) = ∑ a, p i a * ∑ b, p j b * f a b := by
  rw [resample p i (hp.mass i)]
  simp only [Function.update_self,Function.update_of_ne h.symm,one_coordinate hp]

theorem pick (hp : ProductLaw p) {f : (I → V) → ℝ} {a : ℝ}
    (h : independent p f ≤ a) : ∃ z, f z ≤ a := by
  by_contra! hg
  obtain ⟨z,hz,hne⟩ := exists_ne_zero_of_sum_ne_zero (hp.total.trans_ne one_ne_zero)
  have hs : independent p (fun _ => a) < independent p f :=
    sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hg x).le (hp.pos x))
      ⟨z,hz,mul_lt_mul_of_pos_left (hg z) ((hp.pos z).lt_of_ne hne.symm)⟩
  exact h.not_gt ((hp.const a).symm.trans_lt hs)

omit [Fintype I] in
theorem abs_mean {q : V → ℝ} (hn : ∀ v, 0 ≤ q v) (hm : ∑ v, q v = 1)
    {f : V → ℝ} (h : ∀ v, |f v| ≤ 1) : |∑ v, q v * f v| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq hm)
  intro v _
  rw [abs_mul,abs_of_nonneg (hn v)]
  exact mul_le_of_le_one_right (hn v) (h v)

theorem abs_cycle {a b d e : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hd : |d| ≤ 1)
    (he : |e| ≤ 1) : |a*b*d*e| ≤ 1 := by
  simp only [abs_mul]
  exact (mul_le_of_le_one_right (by positivity) he).trans
    ((mul_le_of_le_one_right (by positivity) hd).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hb).trans ha))

omit [Fintype I] in
theorem abs_lifted (hp : ProductLaw p) {U : Table I V}
    (h : ∀ i j u v, |U i j u v| ≤ 1) (i j l r : I) :
    |lifted p U i j l r| ≤ 1 := by
  refine abs_mean (hp.nonneg i) (hp.mass i) fun a =>
    abs_mean (hp.nonneg j) (hp.mass j) fun b =>
    abs_mean (hp.nonneg l) (hp.mass l) fun c =>
    abs_mean (hp.nonneg r) (hp.mass r) fun d => ?_
  exact abs_cycle (h _ _ _ _) (h _ _ _ _) (h _ _ _ _) (h _ _ _ _)

theorem mixed_nonneg (hp : ProductLaw p) (x : I × V) : 0 ≤ mixedWeight p x :=
  div_nonneg (hp.nonneg _ _) (Nat.cast_nonneg _)

theorem mixed_total [Nonempty I] (hp : ProductLaw p) : ∑ x, mixedWeight p x = 1 := by
  simp only [Fintype.sum_prod_type,mixedWeight,← sum_div,hp.mass]
  simp [Fintype.card_ne_zero]

theorem mixedC4_nonneg [Nonempty I] (hp : ProductLaw p) {U : Table I V}
    (hs : ∀ i j u v, U i j u v = U j i v u) :
    0 ≤ mixedC4 p U := by
  rw [← mixed]
  have h : ∀ x y, mixedKernel U x y = mixedKernel U y x := fun _ _ => hs _ _ _ _
  exact (by positivity : 0 ≤ |rectangle (mixedWeight p) (mixedKernel U) ∅ ∅|^4).trans
    (cut_of_four (mixed_nonneg hp) (mixed_total hp) h ∅ ∅)

end Ramsey.CorePartition
