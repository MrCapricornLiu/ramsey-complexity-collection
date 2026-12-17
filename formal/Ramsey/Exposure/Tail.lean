module
public import Ramsey.Exposure.Rules

/-! # Markov bounds after restricting to the old labels -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n j k f : ℕ} {b D : ℝ} {A Q : Site n}

theorem unscale {a c d p : ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (h₁ : d*p ≤ c) (h₂ : c*a ≤ d) : a*p ≤ 1 := by
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc,mul_one]
  exact (mul_le_mul_of_nonneg_right h₂ hp).trans h₁

theorem step_price (p : Setup t r n b) (hk : k = j+f) (hj : 2 ≤ j) :
    (t:ℝ)^k * old n j b * ((n:ℝ)^f * (t:ℝ)^(18*r*k)) ≤ second t r n k b := by
  have h₁ : k-2 = j-2+f := by omega
  have h₂ : k + 18*r*k ≤ 20*r*k := by
    have := Nat.mul_le_mul_right k p.layers
    nlinarith
  unfold old second
  calc
    _ = (n:ℝ)^(k-2) * two (b/2) * (t:ℝ)^(k + 18*r*k) := by
      rw [h₁,pow_add,pow_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul _ (pow_le_pow_right₀ p.one_t h₂) (by positivity)
        (mul_nonneg (by positivity) (nn _))
      exact mul_le_mul_of_nonneg_left (mono (by linarith [p.bpos])) (by positivity)

theorem step_tail (p : Setup t r n b) (h : 2 ≤ (Q ∩ A).card)
    (x : Labels (Fin n) t r) :
    (n:ℝ)^(Q \ A).card * (t:ℝ)^(18*r*Q.card) *
      condAvg A x (fun y => mark (step b A Q y)) ≤ 1 := by
  have := label_ne p.ht r
  by_cases ho : L (Q ∩ A) x ≤ old n (Q ∩ A).card b
  · have hc : 0 < (t:ℝ)^Q.card * old n (Q ∩ A).card b := by
      unfold old
      exact mul_pos (pow_pos p.tpos _) (mul_pos (pow_pos p.npos _) (pos _))
    have hh : second t r n Q.card b * condAvg A x (fun y => mark (step b A Q y)) ≤
        (t:ℝ)^Q.card * old n (Q ∩ A).card b := by
      apply le_trans _ ((projection p.ht A Q x).trans (mul_le_mul_of_nonneg_left ho (by positivity)))
      rw [← avg_left]
      apply avg_mono
      intro y
      by_cases hs : step b A Q y
      · rw [mark_of hs,mul_one]
        exact hs.2.le
      rw [mark_not hs,mul_zero]
      exact L_nn _ _
    have he : Q.card = (Q ∩ A).card + (Q \ A).card := by
      rw [add_comm,← card_union_of_disjoint (show Disjoint (Q \ A) (Q ∩ A) from
        disjoint_sdiff.symm.mono_right inter_subset_right),sdiff_union_inter]
    exact unscale hc (avg_nonneg _ _ (fun _ => mark_nonneg _)) hh (step_price p he h)
  have hz : condAvg A x (fun y => mark (step b A Q y)) ≤ 0 := by
    apply le_trans _ (avg_const A x 0).le
    apply expect_le_expect
    intro y _
    apply le_of_eq
    apply mark_not
    intro hs
    apply ho
    rw [L_congr (y:=pin A x y) (fun _ hi => (pinned (mem_inter.mp hi).2).symm)]
    exact hs.1
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz).trans zero_le_one

theorem forbidden_tail (p : Setup t r n b) (hb : RankBounds t D)
    (hD : D*r*(bits t)^2 ≤ b/4) (J : Site n) (hj : 1 ≤ J.card) :
    (n:ℝ)^(J.card-1) * (t:ℝ)^6 *
      (𝔼 x : Labels (Fin n) t r, mark (forbidden b J x)) ≤ 1 := by
  have hc := mul_pos (pow_pos p.tpos J.card) (pos (b/4))
  apply unscale hc (expect_nonneg fun _ _ => mark_nonneg _) (d:=first t r n J.card b)
  · apply le_trans _ ((L_mean hb p.ht p.layers J).trans
      (mul_le_mul_of_nonneg_left (mono hD) (by positivity)))
    rw [mul_expect]
    apply expect_le_expect
    intro x _
    by_cases h : forbidden b J x
    · rw [mark_of h,mul_one]
      exact h.2.2.le
    rw [mark_not h,mul_zero]
    exact L_nn _ _
  have he : J.card + 6 ≤ 20*r*J.card := by
    have := Nat.mul_le_mul_right J.card p.layers
    nlinarith
  unfold first
  calc
    _ = (n:ℝ)^(J.card-1) * two (b/4) * (t:ℝ)^(J.card+6) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.one_t he)
      (mul_nonneg (by positivity) (nn _))

end Ramsey.Exposure
