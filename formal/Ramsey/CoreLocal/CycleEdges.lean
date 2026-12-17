module
public import Ramsey.CoreLocal.Replacement
public import Ramsey.CoreLocal.Draws
public import Ramsey.CoreLocal.CycleGoal

/-! # Four marked edges and two unmarked chords -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition

variable {I V : Type} {W B J U : Table I V} {H : I → I → ℝ} {i j l r : I}

/-- Crossing the opposite-vertex set of a four-cycle selects its four edges. -/
private def across (L : Finset I) (i j : I) : Prop :=
  (i ∈ L ∧ j ∉ L) ∨ (j ∈ L ∧ i ∉ L)

private def surround (L : Finset I) (J : Table I V) : Table I V :=
  fun i j a b => if across L i j then J i j a b else 1

private def centered (B : Table I V) (H : I → I → ℝ) : Table I V :=
  fun i j a b => B i j a b - H i j

private theorem surround_symm (L : Finset I) (hs : ∀ i j a b, J i j a b = J j i b a) :
    ∀ i j a b, surround L J i j a b = surround L J j i b a := by
  intro i j a b
  have he : across L i j ↔ across L j i := or_comm
  simp only [surround, he, hs i j]

theorem Marking.residual_symm (hm : Marking W B H U) (hw : CoreFlow.Matrix W) :
    ∀ i j a b, U i j a b = U j i b a := by
  intro i j a b
  have h := hm.identity j i b a
  rw [hw.symm j i, hm.symm j i, hm.target j i] at h
  exact add_right_cancel ((hm.identity i j a b).symm.trans h)

private theorem perturb_cycle (L : Finset I) (hm : Marking W B H U) :
    Perturbs W (W * surround L (centered B H)) (surround L U) := by
  intro i j _
  by_cases h : across L i j
  · refine ⟨1-H i j, hm.coeff _ _, fun a b => ?_⟩
    simp only [Pi.mul_apply, surround, ite_eq_left h, centered, hm.identity]
    ring
  · exact ⟨1, by norm_num, fun a b => by simp [surround, h]⟩

private theorem surround_le (L : Finset I) (hb : ∀ i j a b, |J i j a b| ≤ 1)
    (i j : I) (a b : V) : |surround L J i j a b| ≤ 1 := by
  unfold surround
  split
  · exact hb _ _ _ _
  · norm_num

theorem quad_card (hd : Distinct4 i j l r) : ({i,j,l,r} : Finset I).card ≤ 4 := by
  obtain ⟨a,b,c,d,e,f⟩ := hd
  simp [a, b, c, d, e, f]

variable [Fintype I]

private theorem around_four (hd : Distinct4 i j l r)
    (hs : ∀ i j a b, J i j a b = J j i b a) (z : I → V) :
    pairs (surround {i,l} J) {i,j,l,r} z = cycle (sample J z) i j l r := by
  obtain ⟨hij,hil,hir,hjl,hjr,hlr⟩ := hd
  let L : Finset I := {i,l}
  have h := surround_symm L hs
  have hi : i ∉ ({j,l,r} : Finset I) := by simp [hij,hil,hir]
  have hj : j ∉ ({l,r} : Finset I) := by simp [hjl,hjr]
  have hl : l ∉ ({r} : Finset I) := by simp [hlr]
  have hi' : i ∈ L := by simp [L]
  have hj' : j ∉ L := by simp [L, hij.symm, hjl]
  have hl' : l ∈ L := by simp [L]
  have hr' : r ∉ L := by simp [L, hir.symm, hlr.symm]
  change pairs (surround L J) {i,j,l,r} z = _
  have hone : pairs (surround L J) {r} z = 1 := by simp [pairs, edges, prod_filter]
  rw [pairs_insert h hi, pairs_insert h hj, pairs_insert h hl, hone]
  simp [star, prod_insert hj, prod_insert hl, surround, across, hi', hj', hl', hr', cycle, sample]
  rw [hs j i, hs l j, hs r l]
  ring

variable [Fintype V] {p : I → V → ℝ} {k η D : ℝ}

theorem cycle_replacement (hw : CoreFlow.Matrix W) (hm : Marking W B H U)
    (hc : CutAll W k η D) (he : 0 ≤ η+D*k) (hp : ∀ i, Dist (p i) k)
    (hd : Distinct4 i j l r) :
    |independent p (fun z => pairs W {i,j,l,r} z * cycle (sample B z - H) i j l r) -
      lifted p U i j l r| ≤ 24576*(η+D*k) := by
  let L : Finset I := {i,l}
  have hsym : ∀ i j a b, centered B H i j a b = centered B H j i b a := by
    intro i j a b
    simp only [centered, hm.symm i j, hm.target i j]
  have hj (x y a b) : |(W * surround L (centered B H)) x y a b| ≤ 2 := by
    simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (hw.lo x y a b)]
    exact (mul_le_of_le_one_right (hw.lo _ _ _ _)
      (surround_le (J := centered B H) L hm.bounded _ _ _ _)).trans (hw.hi _ _ _ _)
  have hk (x y a b) : |surround L U x y a b| ≤ 2 :=
    (surround_le L hm.residual _ _ _ _).trans (by norm_num)
  have h := replace_pairs hp hc he (quad_card hd) hj hk (perturb_cycle L hm)
  have eq (z : I → V) : pairs (W * surround L (centered B H)) {i,j,l,r} z =
      pairs W {i,j,l,r} z * cycle (sample B z - H) i j l r := by
    have eq' : pairs (W * surround L (centered B H)) {i,j,l,r} z =
        pairs W {i,j,l,r} z * pairs (surround L (centered B H)) {i,j,l,r} z := by
      simp only [pairs, Pi.mul_apply, prod_mul_distrib]
    rw [eq', around_four hd hsym]
    rfl
  have eq' : independent p (pairs (surround L U) {i,j,l,r}) = lifted p U i j l r := by
    have hcy : pairs (surround L U) {i,j,l,r} = fun z => cycle (sample U z) i j l r :=
      funext (around_four hd (hm.residual_symm hw))
    rw [hcy]
    exact (productLaw_of_dist hp).of_distinct4 hd
      (fun a b c d => U i j a b * U j l b c * U l r c d * U r i d a)
  rw [eq', show pairs (W * surround L (centered B H)) {i,j,l,r} = _ from funext eq] at h
  exact h

end Ramsey.CoreLocal
