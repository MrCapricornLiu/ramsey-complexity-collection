module
public import Ramsey.CoreLocal.Trim

/-! # Initial distributions for a seed of the prepared position graph -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition
variable {I V G : Type}

theorem dist_flat {T : I → Finset V} [Fintype V] {H₀ : ℝ} (hH : 0 ≤ H₀)
    (ht : ∀ i, 0 < (T i).card) (ha : ∀ i, 1 / ((T i).card : ℝ) ≤ H₀) (i : I) :
    Dist (flat T i) H₀ := by
  constructor
  · have hn : ((T i).card : ℝ) ≠ 0 := by exact_mod_cast (ht i).ne'
    simp only [flat, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  · intro v
    unfold flat
    split <;> positivity
  · intro v
    unfold flat
    split
    · exact ha i
    · exact hH

private theorem plan_ok {D : I → I → ℝ} (hd : Kernel D) : Kernel (plan D) := by
  constructor
  · intro i
    simp [plan, hd.diag, defer]
  · intro i j
    simp only [plan, hd.symm i j]
  · intro i j
    exact div_nonneg (hd.lo i j) (add_nonneg zero_le_one (hd.lo i j))

variable [Fintype I] [Fintype V] [Fintype G] {A W B : Table I V} {q : I → V → ℝ}
  {g : I → G} {E : G → G → Prop} {D : I → I → ℝ} {ν c : ℝ} {M : ℕ}

theorem preparedMarking (hp : Prepared ν M A c q g E D) (ha : Template A) (hw : Integral W B)
    (hm : ∀ i j u v, CoreFlow.mark W B i j u v =
      (1 - reserved g E i j) * A i j u v + (W i j u v - 1)) :
    Marking W B (price D (reserved g E)) (rest A D (reserved g E)) := by
  have hr (i j : I) : 0 ≤ 1 - reserved g E i j ∧ 1 - reserved g E i j ≤ 1 := by
    unfold reserved flag
    split <;> norm_num
  have ht (i j : I) : 0 ≤ price D (reserved g E) i j ∧ price D (reserved g E) i j ≤ 1 :=
    ⟨mul_nonneg (hr i j).1 (hp.model.lo i j),
      (mul_le_of_le_one_right (hr i j).1 (hp.bound i j)).trans (hr i j).2⟩
  refine ⟨hw.symm,?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [price, reserved, flag, hp.symmetric (g i) (g j), hp.model.symm i j]
  · intro i j u v
    have hb : 0 ≤ B i j u v ∧ B i j u v ≤ 1 := by
      rcases hw.cell i j u v with h|h|h <;> norm_num [h.2]
    exact abs_le.mpr (by constructor <;> linarith only [ht i j,hb])
  · intro i j u v
    have h : |A i j u v - D i j| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith only [ha.lo i j u v,ha.hi i j u v,hp.model.lo i j,hp.bound i j]
    rw [rest, abs_mul, abs_of_nonneg (hr i j).1]
    exact (mul_le_of_le_one_right (hr i j).1 h).trans (hr i j).2
  · intro i j
    exact abs_le.mpr (by constructor <;> linarith only [ht i j])
  · intro i j u v
    have h := hm i j u v
    unfold CoreFlow.mark at h
    unfold rest price
    linarith only [h]

theorem preparedTrim : PreparedTrimGoal := by
  intro I V G _ _ _ _ W B A q g E D T π c H₀ k η N z χ Δ ξ ν s M hp ha hw hm hH hk hη
    hN hc ht hat hC hξ hπ hz hload hr
  have hm' := preparedMarking hp ha hw hm
  exact ⟨hm',trimResult hw hm' (plan_ok hp.model) hH hk hη hN hc (dist_flat hH ht hat)
    (hC.trans hξ) hp.pay hπ hz hload hr⟩

end Ramsey.CoreLocal
