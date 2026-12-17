module
public import Ramsey.AdaptiveCode.Pattern
public import Ramsey.AdaptiveCode.RankBounds
public import Ramsey.AdaptiveCode.RankMinor

/-! # A uniform bound on simultaneous rank patterns -/
@[expose] public section
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {σ κ ι J : Type} [Fintype κ]

/-- Sort by the sum of ranks. In case of a tie, distinct vectors must still
differ in a coordinate in which the later vector is larger. -/
private theorem order_vectors (S : Finset (κ → ℕ)) :
    ∃ e : Fin S.card ≃ S, ∀ i j, i < j → ∃ k, (e i).val k < (e j).val k := by
  let a := S.equivFin.symm
  let wt (i : Fin S.card) := ∑ k, (a i).val k
  let e := (Tuple.sort wt).trans a
  refine ⟨e, ?_⟩
  intro i j hij
  have hle : ∑ k, (e i).val k ≤ ∑ k, (e j).val k := Tuple.monotone_sort wt hij.le
  by_contra! hn
  have hdiff : (e j).val ≠ (e i).val := fun h => hij.ne (e.injective (Subtype.ext h.symm))
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hdiff
  exact hle.not_gt (Finset.sum_lt_sum (fun k _ => hn k)
    ⟨k, mem_univ _, lt_of_le_of_ne (hn k) hk⟩)

variable [Fintype ι] [Fintype J]

/-- All realizable rank vectors, with no restriction on the size or characteristic
of a realizing field. Finiteness follows just from the row count. -/
def rankVectors (M : κ → Matrix ι J (MvPolynomial σ ℤ)) : Finset (κ → ℕ) :=
  (Fintype.piFinset fun _ : κ => Finset.range (Fintype.card ι + 1)).filter fun n =>
    ∃ (F : Type) (_ : Field F) (x : σ → F), rankPattern M F x = n

theorem mem_rankVectors (M : κ → Matrix ι J (MvPolynomial σ ℤ)) (n : κ → ℕ) :
    n ∈ rankVectors M ↔ ∃ (F : Type) (_ : Field F) (x : σ → F), rankPattern M F x = n := by
  constructor
  · exact fun hn => (Finset.mem_filter.mp hn).2
  · rintro ⟨F, hF, x, rfl⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ⟨F, hF, x, rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Matrix.rank_le_card_height _))

private theorem rank_certificate (M : κ → Matrix ι J (MvPolynomial σ ℤ))
    (hM : ∀ k i j, RankEntry (M k i j)) (n : κ → ℕ) (hn : n ∈ rankVectors M) :
    ∃ P : MvPolynomial σ ℤ,
      P.totalDegree ≤ Fintype.card κ * Fintype.card ι ∧
      (∀ a, (P.coeff a).natAbs ≤ (Fintype.card ι).factorial ^ Fintype.card κ) ∧
      (∃ (F : Type) (_ : Field F) (x : σ → F), rankPattern M F x = n ∧
        eval₂ (Int.castRingHom F) x P ≠ 0) ∧
      ∀ (E : Type) [Field E] (y : σ → E), (∃ k, rankPattern M E y k < n k) →
        eval₂ (Int.castRingHom E) y P = 0 := by
  obtain ⟨F, hF, x, hx⟩ := (mem_rankVectors M n).mp hn
  obtain ⟨r, c, hne, hz⟩ := exists_rank_minors M x n hx
  have hsize (k) : n k ≤ Fintype.card ι := by
    rw [← hx]
    exact Matrix.rank_le_card_height _
  let A (k : κ) := (M k).submatrix (r k) (c k)
  obtain ⟨hd, hb⟩ := det_prod_bounds A hsize (fun k i j => hM k (r k i) (c k j))
  exact ⟨∏ k, (A k).det, hd, hb, ⟨F, hF, x, hx, hne⟩, hz⟩

/-- One separating polynomial per realizable rank vector. -/
theorem rank_polynomials (M : κ → Matrix ι J (MvPolynomial σ ℤ))
    (hM : ∀ k i j, RankEntry (M k i j)) :
    ∃ P : Fin (rankVectors M).card → MvPolynomial σ ℤ, Separates P ∧
      (∀ i, (P i).totalDegree ≤ Fintype.card κ * Fintype.card ι) ∧
      ∀ i a, ((P i).coeff a).natAbs ≤ (Fintype.card ι).factorial ^ Fintype.card κ := by
  obtain ⟨e, he⟩ := order_vectors (rankVectors M)
  choose P hd hb hne hz using fun i => rank_certificate M hM (e i).val (e i).property
  refine ⟨P, ?_, hd, hb⟩
  intro i
  obtain ⟨F, hF, x, hx, h⟩ := hne i
  refine ⟨F, hF, x, h, ?_⟩
  intro j hij
  apply hz j F x
  rw [hx]
  exact he i j hij

/-- A single finite set covers all fields and all shared parameter values. -/
theorem rank_patterns : RankGoal := by
  intro σ κ ι J _ _ _ _ M hM
  refine ⟨rankVectors M, ?_, ?_⟩
  · intro F hF x
    exact (mem_rankVectors M _).mpr ⟨F, hF, x, rfl⟩
  · obtain ⟨P, hs, hd, hb⟩ := rank_polynomials M hM
    exact pattern_clog hs hd hb

end Ramsey.AdaptiveCode
