module
public import Ramsey.CorePartition.DegreeMean
public import Ramsey.CorePartition.TypedCost

/-! # The unweighted cut controls the full row error in mean absolute value -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

theorem cut_rows {X : Type} [Fintype X] {μ : X → ℝ} {A : X → X → ℝ} {η : ℝ}
    (h : CutBound μ A η) : (∑ x, |∑ y, μ x * μ y * A x y|) ≤ 2 * η := by
  let f (x : X) := ∑ y, μ x * μ y * A x y
  let S := univ.filter (fun x => 0 ≤ f x)
  let T := univ.filter (fun x => ¬ 0 ≤ f x)
  have he : (∑ x, |f x|) = rectangle μ A S univ - rectangle μ A T univ := by
    rw [← sum_filter_add_sum_filter_not univ (fun x => 0 ≤ f x),sub_eq_add_neg,
      rectangle,rectangle,← sum_neg_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun x hx => ?_) (sum_congr rfl fun x hx => ?_)
    · exact abs_of_nonneg (mem_filter.mp hx).2
    exact abs_of_nonpos (le_of_not_ge (mem_filter.mp hx).2)
  change (∑ x, |f x|) ≤ _
  rw [he]
  linarith only [(abs_le.mp (h S univ)).2,(abs_le.mp (h T univ)).1]

variable {I V C : Type} [Fintype I] [Fintype V] {p : I → V → ℝ} {A B : Table I V} {η : ℝ}

theorem row_scale (p : I → V → ℝ) (A B : Table I V) (i : I) (u : V) :
    (∑ y, mixedWeight p (i,u) * mixedWeight p y *
      (mixedKernel A (i,u) y - mixedKernel B (i,u) y)) =
    p i u * (degree p A i u - degree p B i u) / (Fintype.card I : ℝ)^2 := by
  simp only [degree,mixedWeight,mixedKernel,Fintype.sum_prod_type,← sum_sub_distrib,mul_sum,sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [Nonempty I]

theorem degree_from_cut (hp : ProductLaw p)
    (h : CutBound (mixedWeight p) (fun x y => mixedKernel A x y - mixedKernel B x y) η) :
    (∑ i, ∑ u, p i u * |degree p A i u - degree p B i u|) ≤
      2 * η * (Fintype.card I : ℝ)^2 := by
  have he := cut_rows h
  rw [Fintype.sum_prod_type] at he
  simp only [row_scale,abs_div,abs_mul,abs_of_nonneg (hp.nonneg _ _),
    abs_of_nonneg (sq_nonneg (Fintype.card I:ℝ)),← sum_div] at he
  exact (div_le_iff₀ (by positivity)).mp he

theorem projection_rows (hp : ProductLaw p) {c : I × V → C}
    (h : Regular (mixedWeight p) (mixedKernel A) c η) :
    let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
    independent p (fun r => ∑ i,
      |sampledDegree p (blockTable c J) r i - sampledDegree p A r i|) ≤
      2 * η * (Fintype.card I : ℝ)^2 := by
  let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
  have h' : CutBound (mixedWeight p)
      (fun x y => mixedKernel A x y - mixedKernel (blockTable c J) x y) η := by
    have he := h (fun _ _ => 1) (fun _ _ => by norm_num)
    simp only [one_mul] at he
    exact he
  dsimp only
  rw [independent_fin]
  refine le_trans (le_of_eq ?_) (degree_from_cut hp h')
  refine sum_congr rfl fun i _ => ?_
  refine (one_coordinate hp i (fun u => |degree p (blockTable c J) i u - degree p A i u|)).trans ?_
  exact sum_congr rfl fun u _ => by rw [abs_sub_comm]

end Ramsey.CorePartition
