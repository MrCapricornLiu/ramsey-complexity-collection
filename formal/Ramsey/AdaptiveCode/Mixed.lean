module
public import Ramsey.AdaptiveCode.MixedGoal

/-! # Regularity from the ranks of symbolic mixed-space matrices

A column on a coordinate fiber is the extension by zero of one generator.
Each low array is a sum of such extensions of codewords. The forbidden point
masses supply the other summand of the mixed space. No choice of a basis,
or of a distinguished element of the alphabet, enters the matrix.
-/
@[expose] public section
noncomputable section
open Function Module MvPolynomial
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {ι X I σ F K : Type} [DecidableEq ι] [Field F] [Field K]

theorem mixedMatrix_entry (G : Family ι X) (A : I → X → MvPolynomial σ ℤ)
    (hA : ∀ r x, RankEntry (A r x)) (S J : Finset ι) (b : ι → X) (c : MixedCol ι X I) :
    RankEntry (mixedMatrix G A S J b c) := by
  rcases c with a | ⟨i, a, r⟩
  · simp only [mixedMatrix, Matrix.of_apply]
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · simp only [mixedMatrix, Matrix.of_apply]
    split
    · exact hA r (b i)
    · exact Or.inl rfl

private def onFiber (i : ι) (a : {j : ι // j ≠ i} → X) : (X → F) →ₗ[F] Arr ι X F where
  toFun u b := if fiberKey i b = a then u (b i) else 0
  map_add' u v := by funext b; by_cases h : fiberKey i b = a <;> simp [h]
  map_smul' c u := by funext b; by_cases h : fiberKey i b = a <;> simp [h]

omit [DecidableEq ι] in
private lemma onFiber_apply (i : ι) (a : {j : ι // j ≠ i} → X) (u : X → F) (b : ι → X) :
    onFiber i a u b = if fiberKey i b = a then u (b i) else 0 := rfl

private lemma fiberKey_update (i : ι) (b : ι → X) (x : X) :
    fiberKey i (update b i x) = fiberKey i b := by
  funext j
  exact update_of_ne j.property _ _

private lemma onFiber_low (i : ι) (a : {j : ι // j ≠ i} → X)
    {U : Submodule F (X → F)} {u : X → F} (hu : u ∈ U) : onFiber i a u ∈ low U i := by
  intro b
  by_cases h : fiberKey i b = a
  · simpa [onFiber_apply, fiberKey_update, h] using hu
  · simp [onFiber_apply, fiberKey_update, h]
    exact U.zero_mem

variable [Fintype ι] [Fintype X]

private lemma low_le_of_fibers (i : ι) {U : Submodule F (X → F)}
    {W : Submodule F (Arr ι X F)} (h : ∀ a, U ≤ W.comap (onFiber i a)) :
    low U i ≤ W := by
  intro f hf
  have section_mem (a : {j : ι // j ≠ i} → X) :
      ∃ u ∈ U, ∀ b, fiberKey i b = a → u (b i) = f b := by
    by_cases ha : ∃ b, fiberKey i b = a
    · obtain ⟨b, rfl⟩ := ha
      refine ⟨_, hf b, ?_⟩
      intro c hc
      have e : update b i (c i) = c := by
        funext j
        by_cases hj : j = i
        · simp [hj]
        · rw [update_of_ne hj]
          exact (congrFun hc ⟨j, hj⟩).symm
      exact congrArg f e
    · exact ⟨0, U.zero_mem, fun b hb => (ha ⟨b, hb⟩).elim⟩
  choose u hu he using section_mem
  have decomp : ∑ a, onFiber i a (u a) = f := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (fiberKey i b) (Finset.mem_univ _)]
    · simpa [onFiber_apply] using he (fiberKey i b) b rfl
    · intro a _ ha
      simp [onFiber_apply, Ne.symm ha]
  rw [← decomp]
  exact W.sum_mem fun a _ => h a (hu a)

/-- Specialization commutes with forming the generating columns. The equality
holds for generators with arbitrary polynomial entries. -/
theorem mixedMatrix_rank [Fintype I] (G : Family ι X) (A : I → X → MvPolynomial σ ℤ)
    (F : Type) [Field F] (z : σ → F) (S J : Finset ι) :
    ((mixedMatrix G A S J).map (eval₂ (Int.castRingHom F) z)).rank =
      finrank F (mix (code A F z) G S J) := by
  let M := (mixedMatrix G A S J).map (eval₂ (Int.castRingHom F) z)
  let g (r : I) (x : X) := eval₂ (Int.castRingHom F) z (A r x)
  have point (a : ι → X) : M.col (.inl a) = if G.K S a then 0 else Pi.single a 1 := by
    funext b
    by_cases h : G.K S a <;> by_cases e : b = a <;>
      simp [M, mixedMatrix, h, e]
  have fiber (i : ι) (a : {j : ι // j ≠ i} → X) (r : I) :
      M.col (.inr ⟨i, a, r⟩) = if i ∈ J then onFiber i a (g r) else 0 := by
    funext b
    by_cases h : i ∈ J <;> by_cases e : fiberKey i b = a <;>
      simp [M, mixedMatrix, g, onFiber_apply, h, e]
  rw [Matrix.rank_eq_finrank_span_cols]
  suffices h : Submodule.span F (Set.range M.col) = mix (code A F z) G S J by rw [← h]
  unfold mix
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a | ⟨i, a, r⟩, rfl⟩
    · rw [point]
      split
      · exact Submodule.zero_mem _
      · rename_i ha
        apply Submodule.mem_sup_left
        intro b hb
        have e : b ≠ a := by rintro rfl; exact ha hb
        exact Pi.single_eq_of_ne e _
    · rw [fiber]
      split
      · rename_i hi
        apply Submodule.mem_sup_right
        exact low_le_lows _ hi (onFiber_low i a (Submodule.subset_span ⟨r, rfl⟩))
      · exact Submodule.zero_mem _
  · refine sup_le ?_ (iSup₂_le fun i hi => low_le_of_fibers i fun a => ?_)
    · intro f hf
      rw [← Finset.univ_sum_single f]
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : G.K S a
      · simp [hf a ha]
      have e : Pi.single a (f a) = f a • Pi.single a 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, ?_⟩)
      rw [point, ite_eq_right ha]
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      refine Submodule.subset_span ⟨.inr ⟨i, a, r⟩, ?_⟩
      rw [fiber, ite_eq_left hi]

private theorem rank_step {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (R M N : Submodule F V) (h : N ≤ M) :
    R ⊓ M ≤ N ↔
      finrank F ↥(R ⊔ M) + finrank F N = finrank F ↥(R ⊔ N) + finrank F M := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq R M
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq R N
  constructor
  · intro hl
    have e : R ⊓ M = R ⊓ N := le_antisymm (le_inf inf_le_left hl) (inf_le_inf_left _ h)
    rw [e] at h₁
    omega
  · intro he
    have e : R ⊓ N = R ⊓ M :=
      Submodule.eq_of_le_of_finrank_le (inf_le_inf_left _ h) (by omega)
    rw [← e]
    exact inf_le_right

/-- The four-dimension test applies to any common code on a finite alphabet. -/
theorem detects_iff_mix_finrank (U : Submodule F (X → F)) (G : Family ι X)
    (S : Finset ι) (i : ι) (J : Finset ι) :
    Detects U G S i J ↔
      finrank F (mix U G S (insert i J)) + finrank F (mix U G (S.erase i) J) =
      finrank F (mix U G (S.erase i) (insert i J)) + finrank F (mix U G S J) := by
  have h : mix U G (S.erase i) J ≤ mix U G S J :=
    mix_le _ (fun _ => G.shrink (Finset.erase_subset _ _)) le_rfl
  have e (T) : mix U G T (insert i J) = low U i ⊔ mix U G T J := by
    rw [mix, lows_insert, sup_left_comm, mix]
  rw [e, e]
  exact rank_step _ _ _ h

/-- Transfer regularity between two row spaces, even over unrelated fields. -/
theorem regular_iff_of_mix_finrank_eq (G : Family ι X) (U : Submodule F (X → F))
    (V : Submodule K (X → K))
    (he : ∀ S J, finrank F (mix U G S J) = finrank K (mix V G S J)) (S : Finset ι) :
    Regular U G S ↔ Regular V G S := by
  simp only [Regular, detects_iff_mix_finrank, he]

/-- Read the regularity answer from a numerical table, without accessing the
field, the generators or their parameter values. -/
def regularByRanks (r : Finset ι × Finset ι → ℕ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ J ⊆ S.erase i,
    r (S, insert i J) + r (S.erase i, J) = r (S.erase i, insert i J) + r (S, J)

theorem regular_iff_ranks [Fintype I] (G : Family ι X) (A : I → X → MvPolynomial σ ℤ)
    (F : Type) [Field F] (z : σ → F) (S : Finset ι) :
    Regular (code A F z) G S ↔ regularByRanks (rankPattern (mixedMatrices G A) F z) S := by
  simp only [Regular, detects_iff_mix_finrank, regularByRanks, rankPattern, mixedMatrices,
    mixedMatrix_rank]

/-- Equal rank vectors give identical answers for all queried sets. -/
theorem regular_iff_of_rankPattern_eq [Fintype I] (G : Family ι X)
    (A : I → X → MvPolynomial σ ℤ) (z : σ → F) (w : σ → K)
    (he : rankPattern (mixedMatrices G A) F z = rankPattern (mixedMatrices G A) K w)
    (S : Finset ι) : Regular (code A F z) G S ↔ Regular (code A K w) G S := by
  rw [regular_iff_ranks, regular_iff_ranks, he]

theorem mixed : MixedGoal := by
  intro ι X I σ _ _ _ _ _ G A hA
  exact ⟨mixedMatrix_entry G A hA, mixedMatrix_rank G A,
    fun _ _ _ _ z w => regular_iff_of_rankPattern_eq G A z w⟩

end Ramsey.AdaptiveCode
