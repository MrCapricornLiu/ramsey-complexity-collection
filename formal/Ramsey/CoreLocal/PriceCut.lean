module
public import Ramsey.CoreLocal.TrimCuts

/-! # Recovering the price error on two disjoint sets of positions -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} {H P : I → I → ℝ} {R : I → Finset V} {S T : Finset I}

private theorem mass_union (hs : ∀ i j, H i j = H j i) (hd : Disjoint S T) :
    mass H (S ∪ T) = mass H S + mass H T + ∑ j ∈ T, ∑ i ∈ S, H i j := by
  have eq : (∑ j ∈ T, ∑ i ∈ S, H j i) = ∑ j ∈ T, ∑ i ∈ S, H i j :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hs _ _
  have eq' : (∑ i ∈ S, ∑ j ∈ T, H i j) = ∑ j ∈ T, ∑ i ∈ S, H i j := sum_comm
  simp only [mass, sum_union hd, sum_add_distrib, eq, eq']
  ring

private theorem price_cross {δ : ℝ} (hs : ∀ i j, H i j = H j i) (hk : Kernel P)
    (h : ∀ A, |mass H A - mass P A| ≤ δ) (hd : Disjoint S T) :
    (∑ j ∈ T, ∑ i ∈ S, (H i j - P i j)) ≤ 3*δ := by
  have hx := (abs_le.mp (h (S ∪ T))).2
  rw [mass_union hs hd, mass_union hk.symm hd] at hx
  simp only [sum_sub_distrib]
  linarith only [hx, (abs_le.mp (h S)).1, (abs_le.mp (h T)).1]

variable [Fintype V] {p : I → V → ℝ}

theorem ProductLaw.submass (hp : ProductLaw p) (i : I) (R : Finset V) :
    (∑ v ∈ R, p i v) ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ R) fun v _ _ => hp.nonneg i v).trans
    (hp.mass i).le

theorem price_cut {δ : ℝ} (hp : ProductLaw p) (hs : ∀ i j, H i j = H j i) (hk : Kernel P)
    (h : ∀ A, |mass H A - mass P A| ≤ δ) (hd : Disjoint S T) (R : I → Finset V) :
    (∑ j ∈ T, ∑ v ∈ R j, p j v * ∑ i ∈ S, (H i j - P i j)) ≤ 3*δ := by
  let d (j : I) := ∑ i ∈ S, (H i j - P i j)
  let Z := T.filter fun j => 0 ≤ d j
  have hZ : Disjoint S Z := hd.mono_right (filter_subset _ _)
  refine le_trans ?_ (price_cross hs hk h hZ)
  rw [show Z = T.filter (fun j => 0 ≤ d j) from rfl, sum_filter]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  split
  · exact mul_le_of_le_one_left (by assumption) (hp.submass j (R j))
  · exact mul_nonpos_of_nonneg_of_nonpos (sum_nonneg fun v _ => hp.nonneg j v)
      (le_of_not_ge (by assumption))

end Ramsey.CoreLocal
