module
public import Ramsey.Signed.Factor

/-! # Exact lower bound by induction over the remaining rows -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n κ t : ℕ}

theorem shrink_cost (s : Scale r n κ) (ht : 1 ≤ t) {P : ℝ} (hp : 0 ≤ P) :
    (tiny κ 29)^t * (2 * (2 * (((κ:ℝ)^4)^t * P))) ≤ (tiny κ 24)^t * P := by
  have he : (tiny κ 29)^t * (2 * (2 * (((κ:ℝ)^4)^t * P))) =
      (4 * (((κ:ℝ)^4*tiny κ 29)^t))*P := by rw [mul_pow]; ring
  rw [he,show (29:ℕ)=4+25 by decide,s.pay]
  apply mul_le_mul_of_nonneg_right _ hp
  have h₄ : (4:ℝ) ≤ (κ:ℝ)^t := by
    have hh := pow_le_pow_right₀ s.k1 ht
    rw [pow_one] at hh
    linarith [s.k64]
  apply le_trans (mul_le_mul_of_nonneg_right h₄ (pow_nonneg (s.tiny_pos _).le _))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg s.k0.le (s.tiny_pos _).le)
    (s.coeff le_rfl (by decide)) _

variable {d : ℕ} {ω : Bits r n} {T : Tables r n d} [NeZero n]
    {A B : Finset (Fin r)} {E H : Finset (Edge r)}

theorem CrossMatch.cost (m : CrossMatch A B H t) (ht : Tests (graph ω) d T)
    (good : GoodExact ω κ) (s : Scale r n κ) (htp : 1 ≤ t)
    (h : Z ω T m.restL m.restR E ≤ 2 * patternProb ω m.restL m.restR ∅) :
    |Zpart ω T A B E H| ≤ (tiny κ 24)^t * patternProb ω A B ∅ := by
  apply le_trans (m.Z_bound ht good s htp E)
  have hc := good.nbr.shrink s m.totalSize ∅ ∅
  apply le_trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hc (by norm_num))) (pow_nonneg (s.tiny_pos _).le _))
  exact shrink_cost s htp (good.nbr.pattern_pos s _ _ _).le

theorem Tests.piece_estimate (ht : Tests (graph ω) d T)
    (good : GoodExact ω κ) (s : Scale r n κ)
    (ih : ∀ A' B' : Finset (Fin r), A'.card < A.card →
      Z ω T A' B' E ≤ 2 * patternProb ω A' B' ∅)
    (hH : H ∈ (focus A B E).powerset.erase ∅) :
    |Zpart ω T A B E H| ≤ (tiny κ 24)^(picked H).card * patternProb ω A B ∅ := by
  have hsub := (mem_powerset.mp (mem_erase.mp hH).2).trans (focus_sub A B E)
  let m := (picked_spec H).index hsub
  have htp : 1 ≤ (picked H).card := card_pos.mpr
    (nonempty_iff_ne_empty.mpr (picked_covers.ne (mem_erase.mp hH).1))
  exact m.cost ht good s htp (ih _ _ (by have := m.leftSize; omega))

end

section
variable {r n d κ : ℕ} {ω : Bits r n} {T : Tables r n d} [NeZero n]

theorem Tests.close_step (ht : Tests (graph ω) d T)
    (good : GoodExact ω κ) (s : Scale r n κ)
    (A B : Finset (Fin r)) (E : Finset (Edge r))
    (ih : ∀ A' B' : Finset (Fin r), A'.card < A.card →
      Z ω T A' B' E ≤ 2 * patternProb ω A' B' ∅) :
    |patternProb ω A B ∅ - Z ω T A B E| ≤ tiny κ 16 * patternProb ω A B ∅ := by
  conv_lhs =>
    rw [← ht.identity good.nbr s A B E,Z,← sum_erase_eq_sub (by simp)]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun _ hH => ht.piece_estimate good s ih hH)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (picked_covers.sum_cost s _ (by decide))
    (good.nbr.pattern_pos s _ _ _).le

theorem Tests.Z_close (ht : Tests (graph ω) d T)
    (good : GoodExact ω κ) (s : Scale r n κ)
    (A B : Finset (Fin r)) (E : Finset (Edge r)) :
    |patternProb ω A B ∅ - Z ω T A B E| ≤ tiny κ 16 * patternProb ω A B ∅ := by
  have aux (k : ℕ) : ∀ A' B' : Finset (Fin r), A'.card = k →
      |patternProb ω A' B' ∅ - Z ω T A' B' E| ≤ tiny κ 16 * patternProb ω A' B' ∅ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A' B' hk
      apply ht.close_step good s
      intro A'' B'' hlt
      have he := (abs_le.mp (ih _ (hlt.trans_eq hk) A'' B'' rfl)).1
      have hn := good.nbr.pattern_pos s A'' B'' ∅
      have hh := mul_le_of_le_one_left hn.le (s.tiny_bounded 16)
      linarith
  exact aux _ A B rfl

theorem Tests.Z_le (ht : Tests (graph ω) d T)
    (good : GoodExact ω κ) (s : Scale r n κ)
    (A B : Finset (Fin r)) (E : Finset (Edge r)) :
    Z ω T A B E ≤ (1+tiny κ 8)*patternProb ω A B E := by
  have hz := (abs_le.mp (ht.Z_close good s A B E)).1
  have h₁ : Z ω T A B E ≤ (1+tiny κ 16)*patternProb ω A B ∅ := by linarith
  have h₂ := good.nbr.pattern_ratio s A B E ∅
  apply le_trans (h₁.trans (mul_le_mul_of_nonneg_left h₂
    (add_nonneg zero_le_one (s.tiny_pos _).le)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.one_add_tiny_mul (by decide) (by decide))
    (good.nbr.pattern_pos s _ _ _).le

end

section
variable {r n d κ : ℕ} {ω : Bits r n} {T : Tables r n d}

theorem Tests.focus_dimension [NeZero n] (ht : Tests (graph ω) d T)
    (good : GoodExact ω κ) (s : Scale r n κ)
    (A B : Finset (Fin r)) (E : Finset (Edge r)) :
    (focus A B E).card ≤ d := by
  have h := (ht.neutral_bound A B E).trans
    (mul_le_mul_of_nonneg_left (ht.Z_le good s A B E) (by positivity))
  rw [← mul_assoc ((2:ℝ)^d)] at h
  have hh := le_of_mul_le_mul_right h (good.nbr.pattern_pos s _ _ _)
  by_contra! hn
  have hd : (2:ℝ)^(d+1) ≤ (2:ℝ)^(focus A B E).card := pow_le_pow_right₀ (by norm_num) hn
  rw [pow_succ] at hd
  have ht' := le_of_mul_le_mul_left (hd.trans hh) (by positivity)
  linarith [s.small (a:=8) (by decide)]

theorem GoodExact.exact_dimension [NeZero n] (good : GoodExact ω κ) (s : Scale r n κ) :
    Exact (graph ω) := by
  intro d T ht
  simpa [focus,Edge,Fintype.card_prod] using ht.focus_dimension good s univ univ univ

theorem exact_prob [NeZero n] (s : Scale r n (unitScale n)) (rate : MatchRate n) :
    (𝔼 ω : Bits r n, mark (¬ Exact (graph ω))) ≤ tiny (unitScale n) 1 := by
  apply le_trans _ (good_exact_prob s rate)
  exact expect_le_expect fun ω _ => mark_mono fun h hg => h (hg.exact_dimension s)

theorem exact_of_match (hm : MatchGoal) : ExactGoal := by
  intro ε he
  have hh : ∀ᶠ n : ℕ in atTop, MatchRate n := hm
  filter_upwards [eventually_scale 64,eventually_tiny he,hh] with n hn hε hr
  intro r h₁ hsize
  have s := scale_of hn h₁ hsize
  have : NeZero n := ⟨s.npos.ne'⟩
  exact lt_of_le_of_lt (exact_prob s hr) hε

end


end Ramsey.Signed
