module
public import Ramsey.Signed.ExactResult

/-! # Linear independence conditional on each missing-edge pattern -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {d : ℕ} {I : Type} [Fintype I]

theorem dependency_support {v : I → Dual d}
    (h : ¬ LinearIndependent (ZMod 2) v) :
    ∃ S : Finset I, S.Nonempty ∧ (∑ i ∈ S, v i) = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g,hg,i,hi⟩ := h
  have he : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hh (j : I) : g j • v j = if g j = 1 then v j else 0 := by
    rcases he (g j) with hz|hz <;> simp [hz]
  refine ⟨univ.filter fun j => g j = 1,⟨i,mem_filter.mpr ⟨mem_univ _,(he _).resolve_left hi⟩⟩,?_⟩
  rw [sum_filter]
  simpa only [hh] using hg

theorem support_average (v : I → Dual d) :
    (𝔼 u, ∏ i, (1 + chi u (v i))) =
      ∑ S : Finset I, mark ((∑ i ∈ S, v i) = 0) := by
  simp only [prod_one_add,powerset_univ,← chi_sum,expect_sum_comm,chi_average]

theorem support_lower (v : I → Dual d) :
    1 + mark (¬ LinearIndependent (ZMod 2) v) ≤ 𝔼 u, ∏ i, (1 + chi u (v i)) := by
  rw [support_average]
  let f (S : Finset I) := mark ((∑ i ∈ S, v i) = 0)
  have h₀ : f ∅ = 1 := by simp [f]
  have hn (S) : 0 ≤ f S := mark_nonneg _
  rw [← h₀]
  change f ∅ + _ ≤ ∑ S, f S
  rw [← add_sum_erase _ f (mem_univ ∅)]
  apply add_le_add le_rfl
  by_cases h : ¬ LinearIndependent (ZMod 2) v
  · obtain ⟨S,hs,he⟩ := dependency_support h
    apply le_trans _ (single_le_sum (fun i _ => hn i)
      (mem_erase.mpr ⟨hs.ne_empty,mem_univ S⟩))
    simp [f,h,he]
  rw [mark_not h]
  exact sum_nonneg fun _ _ => hn _

end

section
variable {r n d κ : ℕ} {ω : Bits r n} {T : Tables r n d}

def IndependentAt (T : Tables r n d) (A B : Finset (Fin r)) (E : Finset (Edge r))
    (X Y : Side r n) : Prop :=
  LinearIndependent (ZMod 2) (fun e : ↥(focus A B E) => assigned T X Y e.val)

def dependentProb (ω : Bits r n) (T : Tables r n d) (A B : Finset (Fin r))
    (E : Finset (Edge r)) : ℝ :=
  𝔼 X, 𝔼 Y, mark (Pattern ω A B E X Y ∧ ¬ IndependentAt T A B E X Y)

theorem Tests.residual_lower (ht : Tests (graph ω) d T) (A B : Finset (Fin r))
    (E : Finset (Edge r)) (X Y : Side r n) :
    mark (Pattern ω A B E X Y) + mark (Pattern ω A B E X Y ∧ ¬ IndependentAt T A B E X Y) ≤
      𝔼 u, integrand ω T A B E ∅ u X Y := by
  have hh (u : Dual d) :
      (∏ e ∈ focus A B E, (1 + chi u (assigned T X Y e))) =
        ∏ e : ↥(focus A B E), (1 + chi u (assigned T X Y e.val)) :=
    prod_subtype _ (fun _ => Iff.rfl) _
  simp only [ht.residual_eq,hh,← mul_expect,mark_and]
  rw [← mul_one_add]
  exact mul_le_mul_of_nonneg_left (support_lower _) (mark_nonneg _)

theorem Tests.dependent_bound [NeZero n] (ht : Tests (graph ω) d T)
    (good : GoodExact ω κ) (s : Scale r n κ) (A B : Finset (Fin r)) (E : Finset (Edge r)) :
    dependentProb ω T A B E ≤ tiny κ 8 * patternProb ω A B E := by
  have he : patternProb ω A B E + dependentProb ω T A B E ≤ Z ω T A B E := by
    rw [patternProb,dependentProb,Z,Zpart_order,← expect_add_distrib]
    apply expect_le_expect
    intro X _
    rw [← expect_add_distrib]
    exact expect_le_expect fun Y _ => ht.residual_lower A B E X Y
  linarith [ht.Z_le good s A B E]

end

section
variable {r n d κ : ℕ} {ω : Bits r n} {T : Tables r n d}

theorem Tests.independent_exists [NeZero n] (ht : Tests (graph ω) d T)
    (good : GoodExact ω κ) (s : Scale r n κ) (A B : Finset (Fin r)) (E : Finset (Edge r)) :
    ∃ X Y, Pattern ω A B E X Y ∧ IndependentAt T A B E X Y := by
  by_contra! hn
  have he : dependentProb ω T A B E = patternProb ω A B E := by
    refine expect_congr rfl fun X _ => expect_congr rfl fun Y _ => ?_
    by_cases hp : Pattern ω A B E X Y
    · simp [hp,hn X Y hp]
    simp [hp]
  have hs := ht.dependent_bound good s A B E
  rw [he] at hs
  have hp := good.nbr.pattern_pos s A B E
  have hl : tiny κ 8 < 1 := lt_of_le_of_lt (s.small (by decide)) (by norm_num)
  exact hs.not_gt (mul_lt_of_lt_one_left hp hl)

/-- The error is measured conditionally inside each fixed missing-edge pattern.
Each of these conditional measures is defined because all patterns occur.
The two sets of selected parts may even have different cardinalities. -/
def IndependentPatterns (ω : Bits r n) (ε : ℝ) : Prop :=
  ∀ d (T : Tables r n d), Tests (graph ω) d T →
    ∀ (A B : Finset (Fin r)) (E : Finset (Edge r)),
      0 < patternProb ω A B E ∧
      dependentProb ω T A B E / patternProb ω A B E ≤ ε ∧
      ∃ X Y, Pattern ω A B E X Y ∧ IndependentAt T A B E X Y

theorem GoodExact.independent [NeZero n] (good : GoodExact ω κ) (s : Scale r n κ)
    {ε : ℝ} (he : tiny κ 8 ≤ ε) : IndependentPatterns ω ε := by
  intro d T ht A B E
  have hp := good.nbr.pattern_pos s A B E
  exact ⟨hp, ((div_le_iff₀ hp).mpr (ht.dependent_bound good s A B E)).trans he,
    ht.independent_exists good s A B E⟩

theorem optimal_patterns_rate (s : Scale r n (unitScale n)) (rate : MatchRate n)
    {ε : ℝ} (he : tiny (unitScale n) 8 ≤ ε) :
    (𝔼 ω : Bits r n, mark (¬ (Optimal (graph ω) ∧ IndependentPatterns ω ε))) ≤
      tiny (unitScale n) 1 := by
  have : NeZero n := ⟨s.npos.ne'⟩
  apply le_trans _ (good_exact_prob s rate)
  apply expect_le_expect
  intro ω _
  exact mark_mono fun h hg =>
    h ⟨(optimal_iff _).mpr (hg.exact_dimension s),hg.independent s he⟩

end

section
theorem independence_at {r n : ℕ} (s : Scale r n (unitScale n)) :
    (𝔼 ω : Bits r n,
      mark (¬ (Optimal (graph ω) ∧ IndependentPatterns ω (tiny (unitScale n) 8)))) ≤
      tiny (unitScale n) 1 :=
  optimal_patterns_rate s (match_rate_at s.large) le_rfl

theorem independence :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → 2^(4096*r) ≤ n →
      (𝔼 ω : Bits r n, mark (¬ (Optimal (graph ω) ∧ IndependentPatterns ω ε))) < ε := by
  intro ε he
  filter_upwards [eventually_scale 64,eventually_tiny he] with n hn hε
  intro r hr hsize
  have s := scale_of hn hr hsize
  have h : tiny (unitScale n) 8 ≤ ε :=
    (s.tiny_mono (show 1 ≤ 8 by decide)).trans hε.le
  exact lt_of_le_of_lt (optimal_patterns_rate s (match_rate_at hn) h) hε

end


end Ramsey.Signed
