module
public import Ramsey.CorePartition.TypedCost
public import Ramsey.CorePartition.RandomFour
public import Ramsey.CorePartition.Conditional
public import Ramsey.CoreCost.Tangent

/-! # Four-cycle test on the original and selected label laws -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V C : Type} {A : Table I V} {J : C → C → ℝ}

theorem unit_gap {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |x-y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

theorem weight_bound (hJ : Block J) (a b : C) : |1 - defer (J a b)| ≤ 1 := by
  obtain ⟨h,h',_⟩ := balance _ (hJ.lo a b) (hJ.hi a b)
  exact unit_gap zero_le_one le_rfl h (by linarith)

theorem residual_symm (ha : Template A) (hJ : Block J) (c : I × V → C) (i j : I) (u v : V) :
    residual A c J i j u v = residual A c J j i v u := by
  unfold residual
  rw [ha.symm i j u v,hJ.symm (c (i,u)) (c (j,v))]

theorem residual_bound (ha : Template A) (hJ : Block J) (c : I × V → C) (i j : I) (u v : V) :
    |residual A c J i j u v| ≤ 1 := by
  rw [residual,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bound hJ _ _)).trans
    (unit_gap (ha.lo _ _ _ _) (ha.hi _ _ _ _) (hJ.lo _ _) (hJ.hi _ _))

variable [Fintype I] [Nonempty I] [Fintype V] {p : I → V → ℝ} {c : I × V → C} {η : ℝ}

theorem residual_four (hp : ProductLaw p) (ha : Template A)
    (hr : Regular (mixedWeight p) (mixedKernel A) c η) :
    mixedC4 p (residual A c (CorePartition.density (mixedWeight p) (mixedKernel A) c)) ≤ 4*η := by
  let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
  have hJ : Block J := block_model hp ha c
  have hc : CutBound (mixedWeight p) (mixedKernel (residual A c J)) η :=
    hr (fun a b => 1 - defer (J a b)) (weight_bound hJ)
  rw [← mixed]
  exact (le_abs_self _).trans
    (four_of_cut (mixed_nonneg hp) (mixed_total hp)
      (fun _ _ => residual_bound ha hJ c _ _ _ _) hc)

theorem selected_four [Fintype C] (hp : ProductLaw p) (ha : Template A)
    (hr : Regular (mixedWeight p) (mixedKernel A) c η) :
    independent p (fun r => mixedC4 (selected p c r)
      (residual A c (CorePartition.density (mixedWeight p) (mixedKernel A) c))) ≤
        4*η + 12 / (Fintype.card I : ℝ) := by
  have h := random_law (fun i a => within p c i (c (i,a))) hp hp
    (selected_law hp c) (within_average hp c) (residual_bound ha (block_model hp ha c) c)
  exact h.trans (add_le_add (residual_four hp ha hr) le_rfl)

end Ramsey.CorePartition
