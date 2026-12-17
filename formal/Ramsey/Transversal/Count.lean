module
public import Ramsey.Transversal.CountGoal

/-! # Counting by replacing one coordinate

For each label, compare the child success probability with the parent
probability after fixing that label. Both include the same additive floor.
Averaging the latter probabilities recovers the parent by a bijection.
The pointwise logarithm bound then sums to the entropy penalty in `price`.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace CountProof

/-- Only a label with positive probability needs the comparison between
the child value `a` and the fixed-coordinate value `b`. -/
private theorem log_step {n p a b z : ℝ} (hn : 0 < n) (hp : 0 ≤ p)
    (ha : 0 < a) (hb : 0 ≤ b) (hz : 0 < z) (h : 0 < p → a ≤ b) :
    p * log a - p * log (n * p) - p * log z ≤ b / n / z - p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [zero_mul, sub_self, sub_zero]
    exact div_nonneg (div_nonneg hb hn.le) hz.le
  have ht := div_pos (div_pos ha hn) hz
  calc
    _ = p * log (a / n / z / p) := by
      rw [log_div ht.ne' hp.ne', log_div (div_pos ha hn).ne' hz.ne',
        log_div ha.ne' hn.ne', log_mul hn.ne' hp.ne']
      ring
    _ ≤ p * (a / n / z / p - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht hp)) hp.le
    _ ≤ _ := by
      rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]
      exact sub_le_sub (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (h hp) hn.le) hz.le) le_rfl

variable {I V : Type} [Fintype I] [Fintype V] [Nonempty V]

/-- Swap an independent label with the old entry at position `i`. -/
private theorem refresh [DecidableEq I] (i : I) (f : (I → V) → ℝ) :
    (𝔼 x, 𝔼 y, f (Function.update y i x)) = 𝔼 y, f y := by
  let swap : V × (I → V) → V × (I → V) := fun t => (t.2 i, Function.update t.2 i t.1)
  have inv : Function.Involutive swap := by
    intro t
    simp [swap, Function.update_idem]
  calc
    _ = 𝔼 _ : V, 𝔼 y, f y := by
      rw [← expect_product', ← expect_product', univ_product_univ]
      exact Fintype.expect_bijective swap inv.bijective _ _ fun _ => rfl
    _ = _ := Fintype.expect_const _

private def smoothed (P : (I → V) → Prop) : ℝ :=
  (𝔼 y, flag (P y)) + 1 / (Fintype.card V : ℝ) ^ Fintype.card I

omit [Nonempty V] in
private theorem floor_le (P : (I → V) → Prop) :
    1 / (Fintype.card V : ℝ) ^ Fintype.card I ≤ smoothed P := by
  apply le_add_of_nonneg_left
  exact expect_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

private theorem smoothed_pos (P : (I → V) → Prop) : 0 < smoothed P :=
  lt_of_lt_of_le (by positivity) (floor_le P)

omit [Nonempty V] in
private theorem smoothed_mono {P Q : (I → V) → Prop} (h : ∀ y, P y → Q y) :
    smoothed P ≤ smoothed Q := by
  refine add_le_add (expect_le_expect fun y _ => ?_) le_rfl
  by_cases hp : P y
  · simp [flag, hp, h y hp]
  · rw [flag, ite_eq_right hp]
    exact ite_nonneg zero_le_one le_rfl

private theorem refresh_smoothed [d : DecidableEq I] (i : I) (P : (I → V) → Prop) :
    (𝔼 x, smoothed (fun y => P (Function.update y i x))) = smoothed P := by
  -- Align the enumeration of functions with the one used in smoothed.
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  unfold smoothed
  rw [expect_add_distrib, Fintype.expect_const, refresh i (fun y => flag (P y))]

variable (D : I → I → V → V → Prop)

private theorem floor_score (S : Finset I) (w : I → V → ℝ) :
    -(Fintype.card I : ℝ) * log (Fintype.card V) ≤ score D S w := by
  have h := log_le_log (by positivity) (floor_le (Active D S w))
  rwa [one_div, log_inv, log_pow, ← neg_mul] at h

private theorem empty_score (w : I → V → ℝ) : 0 ≤ score D ∅ w := by
  apply log_nonneg
  have h (y : I → V) : Active D ∅ w y := by simp [Active]
  simp only [flag, h, ite_true, Fintype.expect_const]
  exact le_add_of_nonneg_right (by positivity)

private theorem root_score :
    score D univ (startWeights I V) =
      log ((number D : ℝ) + 1) - Fintype.card I * log (Fintype.card V) := by
  have h (y : I → V) : Active D univ (startWeights I V) y ↔ Solution D y := by
    simp [Active, Solution, startWeights, Fintype.card_pos]
  unfold score
  simp only [h, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    flag, sum_boole]
  rw [← add_div, log_div (by positivity) (by positivity), log_pow]
  rfl

private theorem step [DecidableEq I] (S : Finset I) (w : I → V → ℝ) (i : I)
    (p : V → ℝ) (w' : V → I → V → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : (∑ x, p x) = 1)
    (h : ∀ x, 0 < p x → ∀ y, Active D (S.erase i) (w' x) y →
      Active D S w (Function.update y i x)) :
    (∑ x, p x * score D (S.erase i) (w' x)) - price p ≤ score D S w := by
  let z := smoothed (Active D S w)
  let b := fun x => smoothed (fun y => Active D S w (Function.update y i x))
  have hz : 0 < z := smoothed_pos _
  have hb : (𝔼 x, b x) = z := refresh_smoothed i (Active D S w)
  have pointwise (x : V) :
      p x * score D (S.erase i) (w' x) - p x * log (Fintype.card V * p x) -
        p x * score D S w ≤ b x / Fintype.card V / z - p x :=
    log_step (by positivity) (hp x) (smoothed_pos (Active D (S.erase i) (w' x)))
      (smoothed_pos _).le hz (fun hx => smoothed_mono (h x hx))
  have bound := sum_le_sum (s := univ) fun x _ => pointwise x
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hs, one_mul,
    sum_sub_distrib, ← sum_div, ← sum_div, ← Fintype.expect_eq_sum_div_card,
    hb, div_self hz.ne', hs, sub_self] at bound
  exact sub_nonpos.mp bound

end CountProof

theorem score_count : CountGoal := by
  intro I V _ _ _ _ D
  exact ⟨CountProof.floor_score D, CountProof.empty_score D, CountProof.root_score D,
    CountProof.step D⟩

end Ramsey.Transversal
