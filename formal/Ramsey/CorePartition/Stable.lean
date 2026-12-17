module
public import Ramsey.CorePartition.StableBuckets
public import Ramsey.CorePartition.StableRepresentatives

/-! # Uniformly bounded group count with stable cost and row estimates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

theorem row_loss_scale {k C : ℕ} {δ η : ℝ} (hk : 1 ≤ (k:ℝ))
    (hd : 0 < δ) (hu : δ ≤ 1/4) (hk' : (8/δ)^2 ≤ (k:ℝ))
    (h : 4*η + 12/(k:ℝ) + (k:ℝ) * C * (9/(k:ℝ)^2) ≤ δ^2) :
    rowLoss k C η (9/(k:ℝ)^2) ≤ δ*(k:ℝ)^2 := by
  have h₀ := Real.sqrt_nonneg (k:ℝ)
  have h₁ := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)
  have h₂ : 1 ≤ Real.sqrt (k:ℝ) := le_of_sq_le_sq (by rw [one_pow,h₁]; exact hk) h₀
  have h₃ : 8/δ ≤ Real.sqrt (k:ℝ) := le_of_sq_le_sq (by rw [h₁]; exact hk') h₀
  have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h₃) h₀
  have h₅ : 3 * Real.sqrt (k:ℝ) + 1 ≤ δ/2 * k := by
    linarith only [h₂,h₄,congrArg (fun x => δ*x) h₁]
  have h₆ : 6*η + 12/(k:ℝ) + (k:ℝ) * C * (9/(k:ℝ)^2) ≤ δ/2 := by
    have hv : 0 ≤ 12/(k:ℝ) + (k:ℝ) * C * (9/(k:ℝ)^2) := by positivity
    linarith only [hv,h,mul_le_mul_of_nonneg_left hu hd.le,hd]
  unfold rowLoss
  linarith only [mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left h₆ (sq_nonneg (k:ℝ))]

theorem stable_partition : StablePartitionGoal := by
  intro ν hν
  obtain ⟨δ,η,t,n,H,hd,hu,hl,he,ht,hn,hsize⟩ := scales hν
  obtain ⟨H',hH'⟩ := exists_nat_ge ((8/δ)^2)
  refine ⟨4^t * n,max H H',?_⟩
  intro I V _ _ _ p A hk hp ha d
  have h₀ : ∀ x y, 0 ≤ mixedKernel A x y := fun _ _ => ha.lo _ _ _ _
  have h₁ : ∀ x y, mixedKernel A x y ≤ 1 := fun _ _ => ha.hi _ _ _ _
  obtain ⟨C,hC,c,hcard,hr,_⟩ := regularity η t he ht (I × V) _ _
    (mixed_nonneg hp) (mixed_total hp) h₀ h₁
  obtain ⟨hsmall,hδ,hcycle⟩ := hsize _ _ (max_le_iff.mp hk).1 hcard
  have hs : 0 < 9/(Fintype.card I : ℝ)^2 := by positivity
  have hmin : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=I)
  have hlarge := hH'.trans (Nat.cast_le.mpr (max_le_iff.mp hk).2)
  have hbudget := row_loss_scale hmin hd hu hlarge hsmall
  obtain ⟨r,hvol,hstable,hfour⟩ := stable_representatives hp ha hr hd
    (hu.trans_lt (by norm_num)) hs hbudget d
  have hpos (i : I) := hs.trans_le (hvol i)
  have hcost := sub_le_iff_le_add'.mp (abs_le.mp hstable.cost).2
  obtain ⟨g,E,hgood⟩ := assemble hp ha (block_model hp ha c) hpos hcost hfour hn
    (Nat.mul_le_mul_right _ hcard) hν hl hδ hcycle
  rw [selected_eq hpos] at hgood
  exact ⟨C × Fin n,inferInstance,g,E,_,fun i => fibre c i (c (i,r i)),hvol,hgood,hstable.mono hl⟩

theorem stable_uniform : StableUniformGoal := uniform_of_partition stable_partition

theorem stable_biased : StableBiasedGoal := biased_of_partition stable_partition

end Ramsey.CorePartition
