module
public import Ramsey.UniformMatrix.Support

/-! # Integral rounding by successive choices of individual coordinates -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

open Function

variable {E : Type} [Fintype E] {K : Set (E → ℝ)}

/-- On the remaining set of coordinates use independent signs.
All entries outside the set have already been fixed. -/
private def mixed (S : Finset E) (z : E → ℝ) (w : E → Bool) (j : E) : ℝ :=
  if j ∈ S then spin (w j) else z j

private def remaining (K : Set (E → ℝ)) (S : Finset E) (z : E → ℝ) : ℝ :=
  𝔼 w, support K (mixed S z w)

private theorem step_average {S : Finset E} {i : E} (hi : i ∉ S)
    (z : E → ℝ) :
    remaining K (insert i S) z =
      (remaining K S (update z i 1) + remaining K S (update z i (-1))) / 2 := by
  let f := fun w => support K (mixed (insert i S) z w)
  have one (w : E → Bool) : mixed (insert i S) z w = mixed S (update z i (spin (w i))) w := by
    funext j
    by_cases h : j = i
    · subst j
      simp [mixed, hi]
    · simp [mixed, h]
  have two (w : E → Bool) :
      mixed (insert i S) z (toggle i w) = mixed S (update z i (-spin (w i))) w := by
    funext j
    by_cases h : j = i
    · subst j
      simp [mixed, hi, toggle, spin_not]
    · simp [mixed, h, toggle]
  have hp (w : E → Bool) : f w + f (toggle i w) =
      support K (mixed S (update z i 1) w) + support K (mixed S (update z i (-1)) w) := by
    unfold f
    rw [one, two]
    cases hw : w i <;> simp [spin, add_comm]
  have eq := expect_congr (s := univ) rfl (fun w _ => hp w)
  rw [expect_add_distrib, expect_add_distrib, expect_toggle i f] at eq
  unfold remaining
  change (𝔼 w, f w) = _
  linarith only [eq]

private theorem step_chord (hk : IsCompact K) (hne : K.Nonempty)
    (S : Finset E) (i : E) (z : E → ℝ) {s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    remaining K S (update z i s) ≤
      ((1+s)/2) * remaining K S (update z i 1) + ((1-s)/2) * remaining K S (update z i (-1)) := by
  unfold remaining
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun w _ => ?_
  have e : mixed S (update z i s) w =
      ((1+s)/2) • mixed S (update z i 1) w + ((1-s)/2) • mixed S (update z i (-1)) w := by
    funext j
    by_cases h : j = i
    · subst j
      by_cases hi : i ∈ S <;> simp [mixed, hi] <;> ring
    · by_cases hj : j ∈ S <;> simp [mixed, hj, h] <;> ring
  rw [e]
  exact support_combo hk hne (by linarith) (by linarith) _ _

private theorem round_entry (hk : IsCompact K) (hne : K.Nonempty)
    {S : Finset E} {i : E} (hi : i ∉ S)
    (z : E → ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ s : ℝ, (s = x ∨ (0 < x ∧ s = x-1)) ∧
      remaining K S (update z i s) ≤ remaining K (insert i S) z := by
  rw [step_average hi]
  rcases hx.eq_or_lt with he | hp
  · subst x
    refine ⟨0, Or.inl rfl, ?_⟩
    exact (step_chord hk hne S i z (s := 0) (by norm_num) (by norm_num)).trans_eq (by ring)
  rcases le_total (remaining K S (update z i 1)) (remaining K S (update z i (-1))) with h | h
  · refine ⟨x, Or.inl rfl, (step_chord hk hne S i z (by linarith) hx').trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h hx]
  · refine ⟨x-1, Or.inr ⟨hp, rfl⟩, (step_chord hk hne S i z (by linarith) (by linarith)).trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx')]

/-- If an entry of the fractional vector is zero, the corresponding rounded entry
is forced to be zero. This keeps the compensation on its allowed support. -/
theorem round_integral (hk : IsCompact K) (hne : K.Nonempty)
    (x : E → ℝ) (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1) :
    ∃ M : E → Prop, (∀ i, M i → 0 < x i) ∧
      support K (fun i => x i - flag (M i)) ≤ complexity K := by
  have aux (S : Finset E) (z : E → ℝ) :
      ∃ y : E → ℝ, (∀ i ∈ S, y i = x i ∨ (0 < x i ∧ y i = x i - 1)) ∧
        (∀ i ∉ S, y i = z i) ∧ support K y ≤ remaining K S z := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      have eq (w : E → Bool) : mixed ∅ z w = z := by funext j; simp [mixed]
      refine ⟨z, by simp, fun _ _ => rfl, ?_⟩
      simp [remaining, eq]
    | @insert i S hi ih =>
      obtain ⟨s, hs, hval⟩ := round_entry hk hne hi z (hx i) (hx' i)
      obtain ⟨y, hy, hz, hyval⟩ := ih (update z i s)
      refine ⟨y, ?_, ?_, hyval.trans hval⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rw [hz _ hi, update_self]
          exact hs
        · exact hy j hj
      · intro j hj
        rw [mem_insert, not_or] at hj
        rw [hz _ hj.2, update_of_ne hj.1]
  obtain ⟨y, hy, _, hval⟩ := aux univ 0
  let M := fun i => y i ≠ x i
  have hm (i : E) (h : M i) : 0 < x i ∧ y i = x i - 1 := (hy i (mem_univ _)).resolve_left h
  refine ⟨M, fun i h => (hm i h).1, ?_⟩
  have eq : (fun i => x i - flag (M i)) = y := by
    funext i
    by_cases h : M i
    · simp [flag, h, (hm i h).2]
    · simp [flag, h, show y i = x i from not_not.mp h]
  have eq' (w : E → Bool) : mixed univ 0 w = spin ∘ w := by funext i; simp [mixed]
  rw [eq]
  unfold remaining at hval
  simp_rw [eq'] at hval
  exact hval

end Ramsey.UniformMatrix
