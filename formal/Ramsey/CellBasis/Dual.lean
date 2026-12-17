module
public import Ramsey.CellTree.CellGoal

/-! # Triangular evaluations and interpolation by duality -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellBasis
open Parity CellTree

variable {I W F : Type} [Field F] [AddCommGroup W] [Module F W]

theorem independent_of_tests [Fintype I] (v : I → Dual F W) (weight : I → ℕ)
    (ht : ∀ i, ∃ z, v i z = 1 ∧ ∀ j, weight j ≤ weight i → j ≠ i → v j z = 0) :
    LinearIndependent F v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hj
  let T := univ.filter fun i => c i ≠ 0
  have hn : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image T weight hn
  obtain ⟨z,hz,hzero⟩ := ht i
  have he := LinearMap.congr_fun hc z
  rw [LinearMap.sum_apply,Fintype.sum_eq_single i] at he
  · rw [LinearMap.smul_apply,hz,smul_eq_mul,mul_one] at he
    exact (mem_filter.mp hi).2 he
  · intro k hk
    by_cases h : c k = 0
    · rw [h,zero_smul]
      rfl
    · have hw := hmax k (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [LinearMap.smul_apply,hzero k hw hk,smul_zero]

theorem interpolate [DecidableEq I] [FiniteDimensional F W] {v : I → Dual F W}
    (hi : LinearIndependent F v) (x : I) :
    ∃ z, ∀ y, v y z = if y = x then 1 else 0 := by
  obtain ⟨g,hg⟩ := hi.repr.exists_extend
  let L : Dual F (Dual F W) := (Finsupp.lapply x).comp g
  obtain ⟨z,hz⟩ := (evalEquiv F W).surjective L
  refine ⟨z,?_⟩
  intro y
  let w : Submodule.span F (Set.range v) := ⟨v y,Submodule.subset_span (Set.mem_range_self y)⟩
  have hy : g (v y) = Finsupp.single y 1 :=
    (LinearMap.congr_fun hg w).trans (hi.repr_eq_single y w rfl)
  rw [← Dual.eval_apply,← evalEquiv_apply,hz]
  change g (v y) x = _
  rw [hy,Finsupp.single_apply]

end Ramsey.CellBasis
