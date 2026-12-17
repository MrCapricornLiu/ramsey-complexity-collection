module
public import Ramsey.Exposure.Children

/-! # Conditioning on the next witness and paying for all choices -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n s : ℕ} {b c d : ℝ} {A Q : Site n}

def prize (t r s : ℕ) : ℝ := (t:ℝ)^(12*r*s)

theorem prize_nn (t r s : ℕ) : 0 ≤ prize t r s := by unfold prize; positivity

def entered (b : ℝ) (S A Q : Site n) (x : Labels (Fin n) t r) :=
  mark (step b A Q x) * mark (bad b S x)

theorem condition_step (p : Setup t r n b) (S : Site n)
    (h : ∀ z : Labels (Fin n) t r,
      d * condAvg (A ∪ Q) z (fun w => mark (bad b S w)) ≤ c)
    (x : Labels (Fin n) t r) :
    d * condAvg A x (entered b S A Q) ≤ c * condAvg A x (fun z => mark (step b A Q z)) := by
  have := label_ne p.ht r
  unfold entered
  rw [step_cond (subset_union_left (s₂:=Q)) x _ (step_dep (b:=b)),← avg_left,← avg_left]
  apply avg_mono
  intro z
  rw [mul_left_comm d,mul_comm c]
  exact mul_le_mul_of_nonneg_left (h z) (mark_nonneg _)

theorem pay (p : Setup t r n b) (S : Site n) (x : Labels (Fin n) t r)
    (hQ : 2 ≤ (Q ∩ A).card)
    (h : ∀ z : Labels (Fin n) t r,
      prize t r (t/512) * condAvg (A ∪ Q) z (fun w => mark (bad b S w)) ≤ prize t r (s+Q.card)) :
    (n:ℝ)^(Q \ A).card * (t:ℝ)^(2*(Q ∩ A).card+2) *
      (prize t r (t/512) * condAvg A x (entered b S A Q)) ≤ prize t r s := by
  have h₁ := condition_step p S h x
  have he : 2*(Q ∩ A).card+2 + 12*r*Q.card ≤ 18*r*Q.card := by
    have := card_le_card (inter_subset_left (s₁:=Q) (s₂:=A))
    have := Nat.mul_le_mul_right Q.card p.layers
    nlinarith
  have h₂ := step_tail p hQ x
  have h₃ : prize t r (s+Q.card) = prize t r s * (t:ℝ)^(12*r*Q.card) := by
    unfold prize
    rw [mul_add,pow_add]
  set M := condAvg A x (fun y => mark (step b A Q y))
  have hm : 0 ≤ M := avg_nonneg _ _ (fun _ => mark_nonneg _)
  have h₄ : 0 ≤ prize t r s := prize_nn _ _ _
  calc
    _ ≤ (n:ℝ)^(Q \ A).card * (t:ℝ)^(2*(Q ∩ A).card+2) *
        (prize t r (s+Q.card) * M) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = prize t r s * ((n:ℝ)^(Q \ A).card *
        (t:ℝ)^(2*(Q ∩ A).card+2 + 12*r*Q.card) * M) := by rw [h₃,pow_add]; ring
    _ ≤ prize t r s * ((n:ℝ)^(Q \ A).card * (t:ℝ)^(18*r*Q.card) * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.one_t he) (by positivity)) hm) h₄
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₂ h₄).trans_eq (mul_one _)

theorem bad_union (p : Setup t r n b) {S X : Site n} (hs : S.card = t)
    (hx : X.card ≤ t/512) (y : Labels (Fin n) t r) :
    mark (bad b S y) ≤ children t (X ∪ S) (fun Q => entered b S (X ∪ S) Q y) := by
  have h (Q : Site n) : 0 ≤ entered b S (X ∪ S) Q y :=
    mul_nonneg (mark_nonneg _) (mark_nonneg _)
  by_cases hb : bad b S y
  · obtain ⟨Q,hQ,hc,he⟩ := cover p hs hx hb
    apply le_trans _ (child_le hQ hc _ h)
    rw [entered,mark_of he,one_mul]
  rw [mark_not hb]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _

theorem stopped (p : Setup t r n b) (A S : Site n) (x : Labels (Fin n) t r)
    (hs : t/512 ≤ s) :
    prize t r (t/512) * condAvg A x (fun y => mark (bad b S y)) ≤ prize t r s := by
  have := label_ne p.ht r
  have h : condAvg A x (fun y => mark (bad b S y)) ≤ 1 := by
    apply avg_limit
    intro y
    unfold mark
    split <;> norm_num
  apply le_trans (mul_le_mul_of_nonneg_left h (prize_nn _ _ _))
  rw [mul_one]
  exact pow_le_pow_right₀ p.one_t (Nat.mul_le_mul_left _ hs)

/-- Induct on a bound for the number of remaining steps. A fresh set
can be empty, but every next witness still increases the size counter. -/
theorem histories (p : Setup t r n b) {S : Site n} (hs : S.card = t)
    (l s : ℕ) (hl : t/512 ≤ s+l) (X : Site n) (hx : X.card ≤ s)
    (x : Labels (Fin n) t r) :
    prize t r (t/512) * condAvg (X ∪ S) x (fun y => mark (bad b S y)) ≤ prize t r s := by
  induction l generalizing s X x with
  | zero => exact stopped p _ _ _ (by omega)
  | succ l ih =>
    by_cases h : t/512 ≤ s
    · exact stopped p _ _ _ h
    have hx' : X.card ≤ t/512 := by omega
    have ha : (X ∪ S).card ≤ 2*t := (card_union_le _ _).trans (by omega)
    have hub := avg_mono (X ∪ S) x (bad_union p hs hx')
    apply (mul_le_mul_of_nonneg_left hub (prize_nn _ _ _)).trans
    rw [children_avg _ _ (entered b S (X ∪ S))]
    apply count_children p ha (prize_nn _ _ _) _
    intro Q hq
    apply pay p S x hq
    intro z
    have hq' := card_le_card (inter_subset_left (s₁:=Q) (s₂:=X ∪ S))
    have he : X ∪ S ∪ Q = X ∪ Q ∪ S := by ac_rfl
    rw [he]
    exact ih (s+Q.card) (by omega) (X ∪ Q) ((card_union_le _ _).trans
      (Nat.add_le_add_right hx _)) z

theorem history_bound (p : Setup t r n b) {S : Site n} (hs : S.card = t)
    (x : Labels (Fin n) t r) :
    condAvg S x (fun y => mark (bad b S y)) ≤ two (-12*(r:ℝ)*t) := by
  have h := histories p hs (t/512) 0 (by simp) ∅ (by simp) x
  rw [empty_union,show prize t r 0 = 1 by simp [prize]] at h
  rw [show -12*(r:ℝ)*t = -(12*(r:ℝ)*t) by ring,two_neg,← one_div]
  apply (le_div_iff₀ (pos _)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right p.target (avg_nonneg _ _ (fun _ => mark_nonneg _))).trans h

end Ramsey.Exposure
