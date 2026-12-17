module
public import Ramsey.UniformMatrix.Graph
public import Ramsey.UniformMatrix.Moment

/-! # Finite simultaneous estimates in the original XOR graph model -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

open Real

variable {V : Type}

/-- A size-sensitive rectangle estimate before substituting any polynomial scales. -/
def Balanced (g : BitsGraph V) (c : Bool) (r : ℝ) : Prop :=
  ∀ R : V → V → Prop, (∀ x y, R x y → x ≠ y ∧ edge g x y ≠ c) →
    ∃ M : V → V → Prop, (∀ x y, M x y → x ≠ y ∧ edge g x y = c) ∧
      ∀ B C : Finset V, 0 < B.card → 0 < C.card →
        |∑ p ∈ B ×ˢ C, (flag (M p.1 p.2) - flag (R p.1 p.2))| ≤
          r * √(((B.card : ℝ) * C.card) * ((B.card : ℝ) + C.card))

variable [Fintype V]

theorem balanced_of_certificate (g : BitsGraph V) (c : Bool) {r : ℝ}
    (h : certificate (tests V) (bad g c) (good g c) + complexity (tests V) ≤ r) :
    Balanced g c r := by
  intro R hR
  let D := fun p : V × V => R p.1 p.2
  have hd : ∀ p, D p → bad g c p := fun p => hR _ _
  obtain ⟨M, hm, hM⟩ := integral (compact_tests V) ⟨0, zero_mem_tests V⟩
    (convex_tests V) (bad g c) (good g c) D hd
  refine ⟨fun x y => M (x,y), fun x y => hm (x,y), ?_⟩
  intro B C hB hC
  have hb := sum_abs_le_of_tests (fun p => flag (D p) - flag (M p))
    (fun u hu => (hM u hu).trans h) B C hB hC
  rw [sum_sub_distrib, abs_sub_comm] at hb
  rw [sum_sub_distrib]
  exact hb

/-- At fixed threshold `u`, a single failure bound covers all masks, all
rectangles and both colors. It is uniform in the vertex type. -/
theorem finite_bound (V : Type) [Fintype V] (t u : ℝ)
    (ht : 1 ≤ t) (he : 2 * (exp 1)^2 ≤ t)
    (hn : (Fintype.card V : ℝ) * exp (-(t^2)/2) ≤ 1) (hu : 0 < u) :
    (𝔼 g : BitsGraph V, flag (¬ ∀ c, Balanced g c (u + 2*t))) ≤ 8*t/u := by
  let cost := fun c (g : BitsGraph V) => certificate (tests V) (bad g c) (good g c)
  have hc := complexity_bound V t ht he hn
  have avg (c : Bool) : (𝔼 g, cost c g) ≤ 4*t := by
    apply (expected_certificate (compact_tests V) ⟨0, zero_mem_tests V⟩ c).trans
    linarith only [hc]
  have tail (c : Bool) : (𝔼 g, flag (u < cost c g)) ≤ 4*t/u := by
    rw [le_div_iff₀ hu, expect_mul]
    refine le_trans (expect_le_expect fun g _ => ?_) (avg c)
    by_cases h : u < cost c g
    · simp only [flag, ite_eq_left h, one_mul]
      exact h.le
    · simp only [flag, ite_eq_right h, zero_mul]
      exact certificate_nonneg (compact_tests V) (zero_mem_tests V) _ _
  calc
    _ ≤ (Fintype.card Bool : ℝ) * (4*t/u) := by
      apply flag_union_bound _ (fun c g => u < cost c g) _ tail
      intro g hg
      obtain ⟨c, h⟩ := not_forall.mp hg
      refine ⟨c, lt_of_not_ge (fun hle => h ?_)⟩
      exact balanced_of_certificate g c (add_le_add hle hc)
    _ = _ := by rw [Fintype.card_bool, Nat.cast_ofNat]; ring

end Ramsey.UniformMatrix
