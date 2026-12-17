module
public import Ramsey.Unary.Transversal
public import Ramsey.Unary.Exponents
public import Ramsey.Unary.Fixed

/-! # Density scaled by the size of a block, with arbitrary fixed overlaps -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

private lemma ambient {a n k q : ℕ} {p r s : ℝ}
    (h : Room a k (a/2) q p r s) (hn : a ≤ n) (hn' : n ≤ a^2) :
    Room n k a q p r s := by
  refine ⟨h.n_pos.trans hn,h.k_le.trans hn,h.q_ge,h.p_pos,h.p_le,
    h.r_pos,h.r_le,h.s_pos,h.price,?_⟩
  have hn₂ : (n:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast hn'
  have hl : log ((n:ℝ)+1) ≤ 2*log ((a:ℝ)+1) := by
    refine (log_le_log (by positivity) (show (n:ℝ)+1 ≤ ((a:ℝ)+1)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) a])).trans ?_
    rw [log_pow]
    norm_num
  have ha : 2*((a/2:ℕ):ℝ) ≤ a := by exact_mod_cast (show 2*(a/2) ≤ a by omega)
  have hp := h.p_pos
  have hr := h.r_pos
  calc
    _ ≤ 256*(q:ℝ)*(2*log ((a:ℝ)+1)) := by gcongr
    _ = 2*(256*(q:ℝ)*log ((a:ℝ)+1)) := by ring
    _ ≤ 2*(r*((a/2:ℕ):ℝ)*p^(2*q-2)) := mul_le_mul_of_nonneg_left h.room (by norm_num)
    _ = r*(2*((a/2:ℕ):ℝ))*p^(2*q-2) := by ring
    _ ≤ _ := by gcongr

theorem blocks : BlocksGoal := by
  intro α b c d hα hb hc hd he
  filter_upwards [make_room hα hb hd hc (le_refl 0) (by linarith)] with a ha
  have ha' : 2 ≤ a := by exact_mod_cast ha.1
  intro k hk hkn V _ _ hn hn' A hA
  have hr : Room (Fintype.card V) (Fintype.card (Fin k)) a (level α d k)
      (density α a k) ((a:ℝ)^(-b)) (price α b d a k) := by
    rw [Fintype.card_fin]
    apply ambient _ hn hn'
    apply ha.2.2 _ _ hk hkn
    rw [rpow_zero,mul_one]
    exact_mod_cast (show a ≤ 12*(a/2) by omega)
  have hp := hr.fixed A (fun i => (hA i).ge)
  have ht := transversal_probability hr.p_pos.le hr.p_le A hA
  have hsum : (a:ℝ)^k * (density α a k)^(k.choose 2) + 1/((Fintype.card V:ℝ)+1) ≤
      risk a k (density α a k) := by
    unfold risk
    gcongr
  refine le_trans (split_probability hr.p_pos.le hr.p_le ?_)
    (((add_le_add ht hp).trans hsum).trans (hk.risk_le hα (by linarith [ha.1])))
  intro R sym irr hbad
  by_cases hs : ∃ x, (grid R A).K univ x
  · exact .inl hs
  exact .inr fun h => hbad ⟨hs,hr.hard sym irr h⟩

end Ramsey.Unary
