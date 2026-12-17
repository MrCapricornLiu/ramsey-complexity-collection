module
public import Ramsey.Unary.Targets

/-! # The common numerical estimate for sampling and adversarial orders -/
@[expose] public section
noncomputable section
open Real
namespace Ramsey.Unary

def quota (a w : ℕ) (p : ℝ) : ℕ := ⌊(a:ℝ)*p^w/8⌋₊
def tries (n w : ℕ) (p : ℝ) : ℕ := ⌈16*log ((n:ℝ)+1)/p^w⌉₊

namespace Room
variable {n k a w q : ℕ} {p r s : ℝ}

lemma half_le_log (hn : 1 ≤ n) : 1/2 ≤ log ((n:ℝ)+1) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  have := (inv_le_comm₀ (by positivity : 0 < (n:ℝ)+1) (by norm_num : (0:ℝ) < 1/2)).mpr
  linarith [this (by norm_num; linarith)]

lemma exp_error {h : ℕ} {x : ℝ}
    (hx : x ≤ -((h:ℝ)+1) * log ((n:ℝ)+1)) :
    ((n:ℝ)+1)^h * exp x ≤ 1/((n:ℝ)+1) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  rw [← exp_log hn, ← exp_nat_mul, ← exp_add, one_div, ← exp_neg, exp_le_exp]
  linarith

lemma loss_error (hk : k ≤ n) {x : ℝ}
    (hx : x ≤ -((w:ℝ)+2) * log ((n:ℝ)+1)) :
    loss n k w (exp x) ≤ 1/((n:ℝ)+1) := by
  refine le_trans ?_ (exp_error (n := n) (h := w+1) (x := x)
    (by push_cast; linarith))
  unfold loss
  rw [pow_succ']
  gcongr
  exact le_trans (by exact_mod_cast hk : (k:ℝ) ≤ n) (le_add_of_nonneg_right zero_le_one)

variable (h : Room n k a q p r s)
include h

lemma plenty : 256*(q:ℝ)*log ((n:ℝ)+1) ≤ a*p^(2*q-2) :=
  h.room.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) h.r_le) (pow_nonneg h.p_pos.le _))

lemma qlog : 1 ≤ (q:ℝ)*log ((n:ℝ)+1) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast h.q_ge
  nlinarith [half_le_log h.n_pos]

lemma a_pos : 1 ≤ a := by
  by_contra! he
  have : a = 0 := by omega
  have z := h.plenty
  rw [this,Nat.cast_zero,zero_mul] at z
  linarith [h.qlog]

lemma mask (hw : w = 2*q-2) {D : ℕ} (hd : (a:ℝ)*p^w/8 - 1 ≤ D) :
    s * r^q + loss n k w ((1-r)^D) ≤ 1 := by
  have hlog := half_le_log h.n_pos
  have hwq : (w:ℝ) + 2 = 2*q := by
    have h2 := h.q_ge
    exact_mod_cast (show w + 2 = 2*q by omega)
  have hm := mul_le_mul_of_nonneg_left hd h.r_pos.le
  have hr := h.room
  rw [← hw] at hr
  have he : (D:ℝ)*(-r) ≤ -((w:ℝ)+2) * log ((n:ℝ)+1) := by
    rw [hwq]
    linarith [h.qlog,h.r_le]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.n_pos
  have le : 1/((n:ℝ)+1) ≤ 1/2 := by gcongr; linarith
  refine (add_le_add h.price (le_trans ?_ ((loss_error h.k_le he).trans le))).trans (by norm_num)
  unfold loss
  rw [exp_nat_mul]
  have h0 := sub_nonneg.mpr h.r_le
  gcongr
  linarith [add_one_le_exp (-r)]

lemma attempts (hw : w = 2*q-2) :
    1 ≤ tries n w p ∧ 2*(w * tries n w p) ≤ a := by
  have hl := half_le_log h.n_pos
  have hl' : 0 < log ((n:ℝ)+1) := by linarith
  have hp := pow_pos h.p_pos w
  have ht : 0 < tries n w p := Nat.ceil_pos.mpr (by positivity)
  refine ⟨ht, ?_⟩
  have he : (tries n w p : ℝ)*p^w ≤ 18 * log ((n:ℝ)+1) := by
    have hv := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*log ((n:ℝ)+1)/p^w)
    have hu := mul_lt_mul_of_pos_right hv hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at hu
    unfold tries
    linarith [pow_le_one₀ h.p_pos.le h.p_le (n := w)]
  have ht' : (2:ℝ)*((w:ℝ) * tries n w p) ≤ a := by
    apply le_of_mul_le_mul_right _ hp
    have hv : (w:ℝ) ≤ 2*q := by exact_mod_cast (show w ≤ 2*q by omega)
    have hc := h.plenty
    rw [← hw] at hc
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) w),
      mul_le_mul_of_nonneg_right hv hl'.le, h.qlog]
  exact_mod_cast ht'

lemma graph_error (hw : w = 2*q-2) :
    loss n k w (exp ((quota a w p : ℝ) - ((a-w:ℕ):ℝ)*p^w/2)) ≤ 1/((n:ℝ)+1) := by
  obtain ⟨ht, hu⟩ := h.attempts hw
  have hwa : 2*w ≤ a :=
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right w ht)).trans hu
  have hwa' : 2*(w:ℝ) ≤ a := by exact_mod_cast hwa
  have h2 := h.q_ge
  have hwq : (w:ℝ) + 2 = 2*q := by exact_mod_cast (show w + 2 = 2*q by omega)
  apply loss_error h.k_le
  rw [hwq,Nat.cast_sub (by omega : w ≤ a)]
  have hc := h.plenty
  rw [← hw] at hc
  have hp := pow_pos h.p_pos w
  have hh : (quota a w p : ℝ) ≤ (a:ℝ)*p^w/8 := Nat.floor_le (by positivity)
  linarith [mul_le_mul_of_nonneg_right hwa' hp.le,h.qlog]

lemma packing_error (hw : w = 2*q-2) :
    packingLoss n a (tries n w p) w (quota a w p) p ≤ 1/((n:ℝ)+1) := by
  obtain ⟨_, hu⟩ := h.attempts hw
  have hp := pow_pos h.p_pos w
  have ht : 16*log ((n:ℝ)+1) ≤ (tries n w p:ℝ)*p^w :=
    (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hh : (quota a w p : ℝ) ≤ (a:ℝ)*p^w/8 := Nat.floor_le (by positivity)
  have ha := h.a_pos
  have he : ((a+w*tries n w p:ℕ):ℝ) + 1 ≤ 3*(a:ℝ) := by
    exact_mod_cast (show a+w*tries n w p+1 ≤ 3*a by omega)
  apply exp_error
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (tries n w p)),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_right he (show 0 ≤ log ((n:ℝ)+1) by linarith [half_le_log h.n_pos]),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a)
      (show 0 ≤ log ((n:ℝ)+1) by linarith [half_le_log h.n_pos])]

end Room
end Ramsey.Unary
