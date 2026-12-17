module
public import Ramsey.CorePartition.CutRows
public import Ramsey.CorePartition.Residual

/-! # Conditioning a row on its representative and omitting its diagonal term -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V C : Type} [Fintype I] {J : C → C → ℝ}

theorem typed_load (c : I × V → C) (J : C → C → ℝ) (i : I) (u : V) (r : I → V) :
    load (typed c (Function.update r i u) J) univ i + blockTable c J i i u (r i) =
      ∑ j, blockTable c J i j u (r j) := by
  have he : blockTable c J i i u (r i) =
      ∑ j, if i = j then blockTable c J i j u (r j) else 0 :=
    (Fintype.sum_ite_eq i (fun j => blockTable c J i j u (r j))).symm
  rw [load,he,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [typed]
  simp only [typed,ite_eq_right hij,Function.update_self,Function.update_of_ne (Ne.symm hij),
    add_zero,blockTable]

variable [Fintype V] {p : I → V → ℝ} {A : Table I V}

theorem fixed_row (hp : ProductLaw p) (hJ : Block J) (c : I × V → C) (i : I) (u : V) :
    independent p (fun r => |load (typed c (Function.update r i u) J) univ i -
      degree p (blockTable c J) i u|) ≤ Real.sqrt (Fintype.card I) + 1 := by
  let f := fun j v => blockTable c J i j u v
  have hf (j : I) (v w : V) : |f j v - f j w| ≤ 1 :=
    unit_gap (hJ.lo _ _) (hJ.hi _ _) (hJ.lo _ _) (hJ.hi _ _)
  let F (r : I → V) := |(∑ j, f j (r j)) - degree p (blockTable c J) i u|
  have hF : independent p F ≤ Real.sqrt (Fintype.card I) := by
    have h := fluctuation hp zero_le_one hf
    rw [mul_one] at h
    exact h
  refine le_trans (b:=independent p (fun r => F r + 1)) (hp.mono ?_) ?_
  · intro r
    have hx := typed_load c J i u r
    have h₀ : 0 ≤ blockTable c J i i u (r i) := hJ.lo _ _
    have h₁ : blockTable c J i i u (r i) ≤ 1 := hJ.hi _ _
    unfold F f
    rw [← hx]
    have hgap := abs_le.mp (le_refl
      |load (typed c (Function.update r i u) J) univ i + blockTable c J i i u (r i) -
        degree p (blockTable c J) i u|)
    rw [abs_le]
    constructor <;> linarith only [h₀,h₁,hgap.1,hgap.2]
  rw [independent_add,hp.const]
  exact add_le_add hF le_rfl

theorem single_row (hp : ProductLaw p) (hJ : Block J) (c : I × V → C) (i : I) :
    independent p (fun r => |load (typed c r J) univ i -
      sampledDegree p (blockTable c J) r i|) ≤ Real.sqrt (Fintype.card I) + 1 := by
  rw [resample p i (hp.mass i)]
  simp only [sampledDegree,Function.update_self]
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (fixed_row hp hJ c i u) (hp.nonneg i u)).trans_eq ?_
  rw [← sum_mul,hp.mass,one_mul]

theorem typed_rows (hp : ProductLaw p) (hJ : Block J) (c : I × V → C) :
    independent p (fun r => rowDistance (typed c r J) (sampledDegree p (blockTable c J) r)) ≤
      Fintype.card I * (Real.sqrt (Fintype.card I) + 1) := by
  simp only [rowDistance,independent_fin]
  refine (sum_le_sum fun i _ => single_row hp hJ c i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem original_rows [Nonempty I] (hp : ProductLaw p) (ha : Template A)
    {c : I × V → C} {η : ℝ} (hr : Regular (mixedWeight p) (mixedKernel A) c η) :
    let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
    independent p (fun r => rowDistance (typed c r J) (sampledDegree p A r)) ≤
      Fintype.card I * (Real.sqrt (Fintype.card I) + 1) +
      2 * η * (Fintype.card I : ℝ)^2 := by
  let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
  have hh (r : I → V) : rowDistance (typed c r J) (sampledDegree p A r) ≤
      rowDistance (typed c r J) (sampledDegree p (blockTable c J) r) +
      ∑ i, |sampledDegree p (blockTable c J) r i - sampledDegree p A r i| := by
    rw [rowDistance,rowDistance,← sum_add_distrib]
    exact sum_le_sum fun _ _ => abs_sub_le _ _ _
  refine (hp.mono hh).trans ?_
  rw [independent_add]
  exact add_le_add (typed_rows hp (block_model hp ha c) c) (projection_rows hp hr)

end Ramsey.CorePartition
