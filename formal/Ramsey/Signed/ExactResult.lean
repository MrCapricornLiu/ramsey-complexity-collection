module
public import Ramsey.Signed.ExactBound
public import Ramsey.Matching.Result

/-! # The exact minimum dimension of tests with high probability -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n : ℕ}

def edgeNumber (r : ℕ) : Edge r ≃ Fin (r*r) :=
  Fintype.equivFinOfCardEq (by simp [Edge,Fintype.card_prod])

def canonical (G : SimpleGraph (Vertex r n)) : Tables r n (r*r) :=
  fun i j x y => if G.Adj (left i x) (right j y) then 0 else
    Pi.single (edgeNumber r (i,j)) 1

theorem canonical_coord (G : SimpleGraph (Vertex r n)) (X Y : Side r n) (a b : Fin r) :
    (∑ i, ∑ j, canonical G i j (X i) (Y j)) (edgeNumber r (a,b)) =
      if G.Adj (left a (X a)) (right b (Y b)) then 0 else 1 := by
  have h (i j : Fin r) :
      canonical G i j (X i) (Y j) (edgeNumber r (a,b)) =
        if a = i then (if b = j then
          (if G.Adj (left i (X i)) (right j (Y j)) then 0 else 1) else 0) else 0 := by
    simp only [canonical,ite_apply,Pi.zero_apply,Pi.single_apply,(edgeNumber r).injective.eq_iff,
      Prod.mk.injEq]
    split_ifs <;> simp_all
  simp only [Finset.sum_apply,h]
  rw [sum_eq_single a]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem canonical_tests (G : SimpleGraph (Vertex r n)) : Tests G (r*r) (canonical G) := by
  constructor
  · intro i j x y h
    simp [canonical,h]
  · intro X Y _ _ hm hzero
    obtain ⟨a,b,hn⟩ := hm
    have h := canonical_coord G X Y a b
    rw [hzero,Pi.zero_apply,ite_eq_right hn] at h
    exact zero_ne_one h

def Optimal (G : SimpleGraph (Vertex r n)) : Prop :=
  IsLeast {d : ℕ | ∃ T : Tables r n d, Tests G d T} (r*r)

theorem optimal_iff (G : SimpleGraph (Vertex r n)) : Optimal G ↔ Exact G := by
  constructor
  · intro h d T ht
    exact h.2 ⟨T,ht⟩
  · intro h
    refine ⟨⟨canonical G,canonical_tests G⟩,?_⟩
    rintro d ⟨T,ht⟩
    exact h d T ht

end

section
/-- All admissible sizes under the explicit finite-scale hypotheses. -/
theorem match_rate_at {n : ℕ} (hn : 64 ≤ unitScale n) : MatchRate n := by
  intro t ht hsize
  exact Ramsey.Matching.matching_bound (scale_of hn ht hsize)

theorem exact_dimension : ExactGoal := exact_of_match Ramsey.Matching.result

theorem optimal_at {r n : ℕ} (s : Scale r n (unitScale n)) :
    (𝔼 ω : Bits r n, mark (¬ Optimal (graph ω))) ≤ tiny (unitScale n) 1 := by
  have : NeZero n := ⟨s.npos.ne'⟩
  simp only [optimal_iff]
  exact exact_prob s (match_rate_at s.large)

/-- The least possible dimension is exactly one bit per pair of parts,
uniformly over every number of parts in the stated range. -/
theorem optimal :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → 2^(4096*r) ≤ n →
      (𝔼 ω : Bits r n, mark (¬ Optimal (graph ω))) < ε := by
  simp only [optimal_iff]
  exact exact_dimension

end


end Ramsey.Signed
