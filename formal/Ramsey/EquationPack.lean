module
public import Ramsey.Semantics

@[expose] public section

/-! # Packing Boolean tests into a low-degree equation

Take the OR of at most `a` tests per block. For each basis vector of the
extension, count the nonzero blocks in a row of length `p - 1`. The count
is strictly below the characteristic, and different rows cannot cancel.
-/

noncomputable section
open MvPolynomial
open scoped Classical
namespace Ramsey

variable {σ ι F K : Type} [Field F] [Field K]

private theorem pack_block (L : ι → MvPolynomial σ F)
    (hd : ∀ i, (L i).totalDegree ≤ 1)
    (hbits : ∀ i x, booleanEval (L i) x = 0 ∨ booleanEval (L i) x = 1)
    (s : Finset ι) :
    ∃ Q : MvPolynomial σ F, Q.totalDegree ≤ s.card ∧
      ∀ x, booleanEval Q x = if ∃ i ∈ s, booleanEval (L i) x ≠ 0 then 1 else 0 := by
  refine ⟨1 - ∏ i ∈ s, (1 - L i), ?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ =>
        (totalDegree_sub _ _).trans (max_le (by simp) (hd i))
      _ = _ := by simp
  · intro x
    rw [booleanEval, map_sub, map_one, map_prod]
    split
    · rename_i h
      obtain ⟨i, hi, hne⟩ := h
      rw [Finset.prod_eq_zero hi, sub_zero]
      rw [map_sub, map_one]
      exact sub_eq_zero.mpr ((hbits i x).resolve_left hne).symm
    · rename_i h
      push Not at h
      rw [Finset.prod_eq_one, sub_self]
      intro i hi
      rw [map_sub, map_one]
      change 1 - booleanEval (L i) x = 1
      rw [h i hi, sub_zero]

private theorem pack_count {I : Type} [Fintype I] [Algebra K F]
    {p : ℕ} [CharP K p] (hp : 2 ≤ p) (b : Module.Basis I K F)
    (P : I → Fin (p - 1) → Prop) [∀ i j, Decidable (P i j)] :
    (∑ i, b i * ∑ j, if P i j then (1 : F) else 0) = 0 ↔ ∀ i j, ¬ P i j := by
  let n (i : I) := (Finset.univ.filter (P i)).card
  constructor
  · intro h i j
    have he : ∑ k, (n k : K) • b k = 0 := by
      simpa only [n, Algebra.smul_def, map_natCast, mul_comm, Finset.sum_boole] using h
    have hz := Fintype.linearIndependent_iff.mp b.linearIndependent _ he i
    have hlt : n i < p := by
      refine (Finset.card_le_univ _).trans_lt ?_
      rw [Fintype.card_fin]
      omega
    have hn := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p _).mp hz) hlt
    exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hn) (Finset.mem_univ j)
  · intro h
    simp [h]

/-- A single equation of degree at most `a` enforces simultaneous vanishing
of up to `[F : K] * (p - 1) * a` Boolean-valued affine tests. -/
theorem pack_equation [Algebra K F] [FiniteDimensional K F] [Fintype ι]
    {p a : ℕ} [CharP K p] (hp : 2 ≤ p) (L : ι → MvPolynomial σ F)
    (hd : ∀ i, (L i).totalDegree ≤ 1)
    (hbits : ∀ i x, booleanEval (L i) x = 0 ∨ booleanEval (L i) x = 1)
    (hw : Fintype.card ι ≤ Module.finrank K F * (p - 1) * a) :
    ∃ Q : MvPolynomial σ F, Q.totalDegree ≤ a ∧
      ∀ x, booleanEval Q x = 0 ↔ ∀ i, booleanEval (L i) x = 0 := by
  let I := Fin (Module.finrank K F)
  let J := Fin (p - 1)
  have hc : Fintype.card ι ≤ Fintype.card ((I × J) × Fin a) := by
    simpa [I, J] using hw
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let s (i : I) (j : J) := Finset.univ.filter fun k => (e k).1 = (i, j)
  have hs (i : I) (j : J) : (s i j).card ≤ a := by
    suffices (s i j).card ≤ (Finset.univ : Finset (Fin a)).card by simpa
    refine Finset.card_le_card_of_injOn (fun k => (e k).2) (fun _ _ => Finset.mem_univ _) ?_
    intro u hu v hv h
    exact e.injective (Prod.ext
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) h)
  choose Q hdQ heQ using fun i j => pack_block L hd hbits (s i j)
  let b := Module.finBasis K F
  refine ⟨∑ i, C (b i) * ∑ j, Q i j, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_finsetSum_le fun j _ => (hdQ i j).trans (hs i j)
  · intro x
    simp only [booleanEval, map_sum, map_mul, eval_C]
    change (∑ i, b i * ∑ j, booleanEval (Q i j) x) = 0 ↔ ∀ k, booleanEval (L k) x = 0
    simp only [heQ]
    rw [pack_count hp b (fun i j => ∃ k ∈ s i j, booleanEval (L k) x ≠ 0)]
    constructor
    · intro h k
      by_contra hne
      exact h (e k).1.1 (e k).1.2 ⟨k, by simp [s], hne⟩
    · rintro h i j ⟨k, _, hne⟩
      exact hne (h k)

end Ramsey
