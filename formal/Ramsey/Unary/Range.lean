module
public import Ramsey.Unary.Ordered
public import Ramsey.Unary.Exponents

/-! # Up to n^(1−ε) positions, or n^(1/2−ε) with an arbitrary order -/
@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.Unary

theorem plain_range : RangeGoal := by
  intro α b c d hα hb hc hd he
  filter_upwards [make_room hα hb hd hc (show (0:ℝ) ≤ 0 by norm_num)
    (by linarith)] with n hn
  intro k hk hkn
  have h := hn.2.2 k n hk hkn (by rw [rpow_zero]; linarith [hn.1])
  have u := plain (Fin n) k (level α d k) (density α n k) ((n:ℝ)^(-b)) (price α b d n k) (by simpa only [Fintype.card_fin] using h)
  rw [Fintype.card_fin] at u
  exact u.trans (hk.risk_le hα (by linarith [hn.1]))

private lemma pools_size {n k : ℕ} (hp : 0 < k) (h : 12*k ≤ n) :
    6*k*(n/(6*k)) ≤ n ∧ n ≤ 12*(n/(6*k))*k := by
  have h6 : 0 < 6*k := by omega
  refine ⟨Nat.mul_div_le _ _,?_⟩
  have hr : n < 6*k*(n/(6*k)+1) :=
    (Nat.div_lt_iff_lt_mul h6).mp (by omega) |>.trans_eq (mul_comm _ _)
  rw [show 12*(n/(6*k))*k = 2*(6*k*(n/(6*k))) by ring]
  rw [Nat.mul_add,Nat.mul_one] at hr
  omega

theorem ordered_range : OrderedRangeGoal := by
  intro α b c d hα hb hc hd he
  filter_upwards [make_room hα hb hd hc hc (by linarith)] with n hn
  intro k hk hkn
  have h12 : 12*k ≤ n := by
    exact_mod_cast (show (12:ℝ)*k ≤ n by linarith [hn.2.1])
  obtain ⟨hs,hl⟩ := pools_size (by exact_mod_cast hk.pos hα) h12
  have ha : (n:ℝ) ≤ 12*((n/(6*k):ℕ):ℝ)*(n:ℝ)^c := calc
    _ ≤ (12:ℝ)*((n/(6*k):ℕ):ℝ)*k := by exact_mod_cast hl
    _ ≤ _ := by gcongr
  have h := hn.2.2 k _ hk hkn ha
  have u := sorted (Fin n) k (n/(6*k)) (level α d k) (density α n k) ((n:ℝ)^(-b)) (price α b d n k) (by simpa only [Fintype.card_fin] using hs)
    (by simpa only [Fintype.card_fin] using h)
  rw [Fintype.card_fin] at u
  exact u.trans (hk.risk_le hα (by linarith [hn.1]))

end Ramsey.Unary
