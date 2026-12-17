module
public import Ramsey.AdaptiveCode.RankGoal

/-! # Choosing one surviving minor per rank query -/
@[expose] public section
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators Matrix
namespace Ramsey.AdaptiveCode

variable {σ κ ι J F : Type} [Field F] [Fintype ι] [Fintype J]

private theorem columns_of_rank (A : Matrix ι J F) {n : ℕ} (hn : A.rank = n) :
    ∃ c : Fin n → J, LinearIndependent F (A.col ∘ c) := by
  subst n
  rw [A.rank_eq_finrank_span_cols]
  obtain ⟨v, hv, _, hind⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq F (Set.range A.col)
  choose c hc using hv
  exact ⟨c, (show A.col ∘ c = v from funext hc).symm ▸ hind⟩

/-- Select a column basis, then a row basis on those columns. This also handles
rank zero by taking the empty minor. -/
theorem exists_maximal_minor (A : Matrix ι J F) :
    ∃ (r : Fin A.rank → ι) (c : Fin A.rank → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := columns_of_rank A rfl
  let N := A.submatrix id c
  have hcol : LinearIndependent F Nᵀ.row := hc
  have hrank : Nᵀ.rank = A.rank := hcol.rank_matrix.trans (Fintype.card_fin _)
  obtain ⟨r, hr⟩ := columns_of_rank Nᵀ hrank
  refine ⟨r, c, Matrix.nonsingular_iff_det_ne_zero.mp ?_⟩
  exact Matrix.Nonsingular.of_linearIndependent_row hr

variable [Fintype κ]

omit [Fintype ι] [Fintype J] in
private theorem eval_minor_product (M : κ → Matrix ι J (MvPolynomial σ ℤ))
    {n : κ → ℕ} (r : ∀ k, Fin (n k) → ι) (c : ∀ k, Fin (n k) → J) (x : σ → F) :
    eval₂ (Int.castRingHom F) x (∏ k, ((M k).submatrix (r k) (c k)).det) =
    ∏ k, (((M k).map (eval₂ (Int.castRingHom F) x)).submatrix (r k) (c k)).det := by
  let φ := eval₂Hom (Int.castRingHom F) x
  change φ (∏ k, ((M k).submatrix (r k) (c k)).det) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun k _ => φ.map_det ((M k).submatrix (r k) (c k))

/-- The selected product survives at the original realization and vanishes at any
realization with a smaller rank in at least one coordinate, even in a different field. -/
theorem exists_rank_minors (M : κ → Matrix ι J (MvPolynomial σ ℤ))
    (x : σ → F) (n : κ → ℕ) (hn : rankPattern M F x = n) :
    ∃ (r : ∀ k, Fin (n k) → ι) (c : ∀ k, Fin (n k) → J),
      eval₂ (Int.castRingHom F) x (∏ k, ((M k).submatrix (r k) (c k)).det) ≠ 0 ∧
      ∀ (E : Type) [Field E] (y : σ → E), (∃ k, rankPattern M E y k < n k) →
        eval₂ (Int.castRingHom E) y (∏ k, ((M k).submatrix (r k) (c k)).det) = 0 := by
  subst n
  unfold rankPattern
  choose r c h using fun k => exists_maximal_minor ((M k).map (eval₂ (Int.castRingHom F) x))
  refine ⟨r, c, ?_, ?_⟩
  · rw [eval_minor_product]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => h k
  · intro E _ y hlt
    obtain ⟨k, hk⟩ := hlt
    rw [eval_minor_product]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    by_contra hne
    have hr := Matrix.rank_submatrix_le ((M k).map (eval₂ (Int.castRingHom E) y)) (r k) (c k)
    rw [Matrix.rank_of_det_ne_zero hne, Fintype.card_fin] at hr
    exact hk.not_ge hr

end Ramsey.AdaptiveCode
