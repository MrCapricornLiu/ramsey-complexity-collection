module
public import Ramsey.CoreFlow.TailGoal

/-! # Mass and support of a partial law -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V]
  {W B : Table I V} {k A η D : ℝ} {x z : I → V} {p : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I}

omit [Fintype I] in
theorem Flow.nonneg (h : Flow W k A S x p w) (z) : 0 ≤ w z := by
  induction h with
  | done => simp only [point,flag]; split <;> norm_num
  | step hi hp s q w dom tail ih =>
    exact sum_nonneg fun y hy => mul_nonneg ((hp _ hi).nonneg y) (ih y hy)

theorem sum_mix (p : V → ℝ) (s : Finset V) (g : V → (I → V) → ℝ) :
    (∑ x, mix p s g x) = ∑ y ∈ s, p y * ∑ x, g y x := by
  unfold mix
  rw [sum_comm]
  simp only [mul_sum]

theorem event_mix (p : V → ℝ) (s : Finset V) (g : V → (I → V) → ℝ)
    (E : (I → V) → Prop) :
    event (mix p s g) E = ∑ y ∈ s, p y * event (g y) E := by
  unfold event mix
  simp only [sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

theorem Flow.mass (h : Flow W k A S x p w) : (∑ z, w z) ≤ 1 := by
  induction h with
  | done x p =>
    rw [sum_eq_single_of_mem x (mem_univ x)]
    · simp [point,flag]
    exact fun z _ h => by simp [point,flag,h]
  | @step S x p i hi hp s q w dom tail ih =>
    rw [sum_mix]
    calc
      _ ≤ ∑ y ∈ s, p i y := sum_le_sum (fun y hy =>
        mul_le_of_le_one_right ((hp i hi).nonneg y) (ih y hy))
      _ ≤ ∑ y, p i y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun y _ _ => (hp i hi).nonneg y
      _ = _ := (hp i hi).mass

theorem Flow.at_most (h : Flow W k A S x p w) (E : (I → V) → Prop) : event w E ≤ 1 := by
  apply le_trans _ h.mass
  apply sum_le_sum
  intro a _
  exact mul_le_of_le_one_right (h.nonneg _) (by unfold flag; split <;> norm_num)

omit [Fintype I] in
theorem Flow.support (h : Flow W k A S x p w) (hz : w z ≠ 0) :
    ∀ i ∉ S, z i = x i := by
  induction h with
  | done =>
    simp only [point,flag] at hz
    split at hz
    · subst z; simp
    contradiction
  | @step S x p i hi hp s q w dom tail ih =>
    obtain ⟨y,hy,h⟩ := exists_ne_zero_of_sum_ne_zero hz
    intro j hj
    have h' : j ≠ i := by rintro rfl; contradiction
    rw [ih y hy (right_ne_zero_of_mul h) j (fun hx => hj (mem_of_mem_erase hx)),
      Function.update_of_ne h']

omit [Fintype I] in
theorem Flow.atom (h : Flow W k A S x p w) (i : I) (hi : i ∈ S) :
    Dist (p i) k := by
  cases h with
  | done => simp at hi
  | step _ hp => exact hp _ hi

omit [Fintype I] in
theorem step_value {i : I} {s : Finset V} {q : V → I → V → ℝ} {w' : V → (I → V) → ℝ}
    (tail : ∀ y ∈ s, Flow W k A (S.erase i) (Function.update x i y) (q y) (w' y))
    (hz : mix (p i) s w' z ≠ 0) :
    z i ∈ s ∧ mix (p i) s w' z = p i (z i) * w' (z i) z := by
  have h (y : V) (hy : y ∈ s) (h : p i y * w' y z ≠ 0) : z i = y := by
    simpa only [Function.update_self] using (tail _ hy).support
      (right_ne_zero_of_mul h) i (notMem_erase _ _)
  obtain ⟨y,hy,hne⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hi := (h y hy hne).symm ▸ hy
  refine ⟨hi, sum_eq_single_of_mem _ hi ?_⟩
  intro b hb h'
  exact by_contra fun hn => h' (h b hb hn).symm

end Ramsey.CoreFlow
