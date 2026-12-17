module
public import Ramsey.CorePartition.Assemble
public import Ramsey.CorePartition.Regularity

/-! # Choosing all tolerances before the number of positions -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

theorem scales {ν : ℝ} (hν : 0 < ν) :
    ∃ (δ η : ℝ) (t n H : ℕ), 0 < δ ∧ δ ≤ 1/4 ∧ δ ≤ ν ∧ 0 < η ∧ 1 ≤ t*η^2 ∧ 0 < n ∧
    ∀ k C : ℕ, H ≤ k → C ≤ 4^t →
      4*η + 12/(k:ℝ) + (k:ℝ) * C * (9/(k:ℝ)^2) ≤ δ^2 ∧
      δ + 36*(1/(n:ℝ) + 1/(k:ℝ)) ≤ ν ∧
      δ + 36*(1/(n:ℝ) + 1/(k:ℝ)) < 16*ν^4 := by
  let δ := min (1/4) (min (ν/2) (8*ν^4))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/4 := min_le_left _ _
  have hl : δ ≤ ν/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hu : δ ≤ 8*ν^4 := (min_le_right _ _).trans (min_le_right _ _)
  let η := δ^2/16
  have he : 0 < η := by unfold η; positivity
  obtain ⟨t,ht⟩ := exists_nat_ge (1/η^2)
  obtain ⟨n,hn⟩ := exists_nat_gt (72/δ)
  obtain ⟨H,hH⟩ := exists_nat_gt ((24+18*((4^t:ℕ):ℝ))/δ^2)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hn'' : 72/(n:ℝ) < δ := by
    rw [div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hd).mp hn
  refine ⟨δ,η,t,n,max n H,hd,hd',by linarith only [hl,hν],he,
    (div_le_iff₀ (by positivity)).mp ht,Nat.cast_pos.mp hn',?_⟩
  intro k C hk hC
  have hnk : (n:ℝ) ≤ k := by exact_mod_cast (max_le_iff.mp hk).1
  have hk' := hn'.trans_le hnk
  have hterm : δ + 36*(1/(n:ℝ) + 1/(k:ℝ)) < 2 * δ := by
    have hnn : 72 * (1/(n:ℝ)) < δ := by
      rw [← mul_div_assoc,mul_one]
      exact hn''
    linarith only [hnn,one_div_le_one_div_of_le hn' hnk]
  refine ⟨?_, by linarith only [hterm,hl],by linarith only [hterm,hu]⟩
  have hc : (C:ℝ) ≤ ((4^t:ℕ):ℝ) := by exact_mod_cast hC
  have hHk : (H:ℝ) ≤ k := by exact_mod_cast (max_le_iff.mp hk).2
  have h₁ : (12+9*(C:ℝ))/k ≤ δ^2/2 := by
    rw [div_le_iff₀ hk']
    linarith only [(div_lt_iff₀ (sq_pos_of_pos hd)).mp (hH.trans_le hHk), hc]
  have heq : 12/(k:ℝ) + (k:ℝ) * C * (9/(k:ℝ)^2) = (12+9*(C:ℝ))/k := by
    field_simp
  unfold η
  linarith only [heq,h₁,sq_nonneg δ]

theorem partition : PartitionGoal := by
  intro ν hν
  obtain ⟨δ,η,t,n,H,hd,hu,hl,he,ht,hn,hsize⟩ := scales hν
  refine ⟨4^t * n,H,?_⟩
  intro I V _ _ _ p A hk hp ha
  have h₀ : ∀ x y, 0 ≤ mixedKernel A x y := fun _ _ => ha.lo _ _ _ _
  have h₁ : ∀ x y, mixedKernel A x y ≤ 1 := fun _ _ => ha.hi _ _ _ _
  obtain ⟨C,hC,c,hcard,hr,_⟩ := regularity η t he ht (I × V) _ _
    (mixed_nonneg hp) (mixed_total hp) h₀ h₁
  obtain ⟨hsmall,hδ,hcycle⟩ := hsize _ _ hk hcard
  have hs : 0 < 9/(Fintype.card I : ℝ)^2 := by positivity
  obtain ⟨r,hvol,hcost,hfour⟩ := representatives hp ha hr hd hu hs hsmall
  have hpos (i : I) := hs.trans_le (hvol i)
  obtain ⟨g,E,hgood⟩ := assemble hp ha (block_model hp ha c) hpos hcost hfour hn
    (Nat.mul_le_mul_right _ hcard) hν hl hδ hcycle
  rw [selected_eq hpos] at hgood
  exact ⟨C × Fin n,inferInstance,g,E,_,fun i => fibre c i (c (i,r i)),hvol,hgood⟩

end Ramsey.CorePartition
