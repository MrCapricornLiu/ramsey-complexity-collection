module
public import Ramsey.Transversal.AsymptoticSlack

/-! # List sizes, clipping and the reservoir union bound

All integer powers use the same base N. The accuracy requirement is
met with equality T δ² = 4. Even for an ambient graph of size n^p with p ≤ N,
the negative reservoir exponent is N^50 / 2048 and the positive terms
cost at most 12 N^49.
-/

@[expose] public section
noncomputable section
open Real
namespace Ramsey.Transversal.AsymptoticProof

def lists (N : ℕ) := N^33
def tests (N : ℕ) := 4*N^16
def delta (N : ℕ) := 1/(N:ℝ)^8
def rho (N : ℕ) := 1/(N:ℝ)^4
def cap (N : ℕ) (κ : ℝ) := κ/(lists N:ℝ)

namespace Large
variable {n N k : ℕ} {κ x : ℝ}

theorem N_pos (h : Large n N κ x) : (0:ℝ) < N := zero_lt_one.trans_le h.N_one

theorem size (h : Large n N κ x) : 1 ≤ lists N := by
  have hn : 0 < N := by exact_mod_cast h.N_pos
  exact Nat.one_le_pow _ _ hn

theorem tests_pos (h : Large n N κ x) : 1 ≤ tests N := by
  have hn : 0 < N := by exact_mod_cast h.N_pos
  exact Nat.succ_le_of_lt (by unfold tests; positivity)

theorem accuracy (h : Large n N κ x) : 2 < (tests N:ℝ)*delta N^2 := by
  have hn := h.N_pos
  have he : (tests N:ℝ)*delta N^2 = 4 := by
    rw [delta,div_pow,one_pow,← mul_div_assoc,mul_one,div_eq_iff (by positivity)]
    unfold tests
    push_cast
    ring
  rw [he]
  norm_num

theorem large_list (h : Large n N κ x) : 16 ≤ delta N * lists N := by
  have hn := h.N_pos
  have he : delta N * lists N = (N:ℝ)^25 := by
    rw [delta,div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity)]
    unfold lists
    push_cast
    ring
  rw [he]
  have hN : (16:ℝ) ≤ N := by linarith only [h.big,h.lo]
  exact hN.trans (by simpa using pow_le_pow_right₀ h.N_one (show (1:ℕ) ≤ 25 by decide))

/-- The list length n controls the sampling parameters. Only the
number of choices of a tested subset depends on the ambient size w. -/
theorem law_in (h : Large n N κ x) {p w : ℕ} (hp : p ≤ N) (hnw : n ≤ w) (hw : w ≤ n^p) :
    failure w (lists N) (tests N) (delta N) ≤ 1/(n:ℝ) := by
  have hn := h.n_pos
  have hN := h.N_pos
  have hwp : (0:ℝ) < w := hn.trans_le (by exact_mod_cast hnw)
  have hwlog : log w ≤ (N:ℝ)^3 := calc
    _ ≤ log ((n:ℝ)^p) := log_le_log hwp (by exact_mod_cast hw)
    _ = p * log n := log_pow _ _
    _ ≤ (N:ℝ) * (N:ℝ)^2 := mul_le_mul (by exact_mod_cast hp)
      h.log_hi (zero_le_one.trans h.log_lo) hN.le
    _ = _ := by ring
  have hneg : delta N^2 * (lists N:ℝ)^2 = (N:ℝ)^50 := by
    rw [delta,div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity)]
    unfold lists
    push_cast
    ring
  have htest : ((2*lists N*tests N:ℕ):ℝ)*log 2 ≤ 8*(N:ℝ)^49 := by
    refine (mul_le_mul_of_nonneg_left log_two_le
      (Nat.cast_nonneg (2*lists N*tests N))).trans_eq ?_
    unfold lists tests
    push_cast
    ring
  have hsub : ((2*lists N:ℕ):ℝ)*log w ≤ 2*(N:ℝ)^49 := calc
    _ ≤ ((2*lists N:ℕ):ℝ) * (N:ℝ)^3 := mul_le_mul_of_nonneg_left hwlog (by positivity)
    _ = 2*(N:ℝ)^36 := by unfold lists; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.N_one (by decide)) (by norm_num)
  have hc : log n ≤ (N:ℝ)^49 := h.log_hi.trans (pow_le_pow_right₀ h.N_one (by decide))
  have h₂ := log_two_le.trans (h.log_lo.trans hc)
  have hg : 24576 * (N:ℝ)^49 ≤ (N:ℝ)^50 := by
    rw [show (50:ℕ) = 49+1 by rfl,pow_succ' (N:ℝ) 49]
    exact mul_le_mul_of_nonneg_right (h.big.trans h.lo) (by positivity)
  apply (log_le_log_iff (by unfold failure; positivity) (by positivity)).mp
  unfold failure
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,hneg,
    log_div (by norm_num) hn.ne',log_one]
  linarith only [htest,hsub,hc,h₂,hg]

theorem law (h : Large n N κ x) :
    failure n (lists N) (tests N) (delta N) ≤ 1/(n:ℝ) :=
  h.law_in (by exact_mod_cast h.N_one : 1 ≤ N) le_rfl (by rw [pow_one])

theorem slope (h : Large n N κ x) :
    (1-κ/8) * log n ≤ log ((n:ℝ) * cap N κ) := by
  have hN := h.N_pos
  have hn := h.n_pos
  have hp := h.pos
  have hK : 0 < (lists N:ℝ) := by rw [lists,Nat.cast_pow]; positivity
  have hy := log_le_log hN h.hi
  rw [log_pow,h.log_x] at hy
  rw [cap,log_mul hn.ne' (by positivity),log_div hp.ne' hK.ne',lists,Nat.cast_pow,log_pow]
  push_cast at hy ⊢
  have hl := zero_le_one.trans h.log_lo
  linarith only [hy,h.floor,mul_le_mul_of_nonneg_right h.cube hl,mul_nonneg hp.le hl]

theorem start (h : Large n N κ x) : 1 / (n:ℝ) ≤ cap N κ := by
  have hp := h.pos
  have hn := h.n_pos
  have hN := h.N_pos
  have hu : 0 < cap N κ := by rw [cap,lists,Nat.cast_pow]; positivity
  have hl : 0 ≤ (1-κ/8)*log n :=
    mul_nonneg (by linarith only [h.small]) (zero_le_one.trans h.log_lo)
  rw [div_le_iff₀ hn,mul_comm]
  exact (log_nonneg_iff (mul_pos hn hu)).mp (hl.trans h.slope)

theorem room (h : Large n N κ x) : 2*lists N ≤ n := by
  have hN := h.N_pos
  have hK : 0 < (lists N:ℝ) := by rw [lists,Nat.cast_pow]; positivity
  have h₁ := (div_le_iff₀ h.n_pos).mp h.start
  rw [cap,div_mul_eq_mul_div,le_div_iff₀ hK,one_mul] at h₁
  have hs : 2 * (lists N:ℝ) ≤ n := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h.small h.n_pos.le]
  exact_mod_cast hs

/-- A spare power in the denominator bounds all drift and defect terms
by the same quantity, uniformly for k ≤ x. -/
theorem monomial (h : Large n N κ x) (hk : (k:ℝ) ≤ x) {p q : ℕ} (hpq : p+1 ≤ q) :
    (k:ℝ)^p * (1/(N:ℝ)^q) ≤ 1/x := by
  have hN := h.N_pos
  calc
    _ ≤ (N:ℝ)^p * (1/(N:ℝ)^q) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hk.trans h.lo) p)
        (by positivity)
    _ ≤ (N:ℝ)^p * (1/(N:ℝ)^(p+1)) := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.N_one hpq)) (by positivity)
    _ = 1/(N:ℝ) := by rw [pow_succ]; field_simp
    _ ≤ 1/x := one_div_le_one_div_of_le h.x_pos h.lo

theorem bonus (h : Large n N κ x) (hk : (k:ℝ) ≤ x) :
    k * (2/(bits n*κ) * (k*rho N+4*delta N)) ≤ κ/32 := by
  have hm := zero_lt_one.trans_le h.m_one
  have hp := h.pos
  have hN := h.N_pos
  have hb : 2/(bits n*κ) ≤ 1/32 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hm).mp h.bits_small]
  have h₂ : (k:ℝ)^2*rho N ≤ 1/x := h.monomial hk (by decide : 2+1 ≤ 4)
  have h₁ : (k:ℝ)*delta N ≤ 1/x := by
    simpa only [pow_one,delta] using h.monomial hk (by decide : 1+1 ≤ 8)
  calc
    _ = 2/(bits n*κ) * ((k:ℝ)^2 * rho N + 4*(k * delta N)) := by ring
    _ ≤ 1/32 * ((k:ℝ)^2 * rho N + 4*(k * delta N)) :=
      mul_le_mul_of_nonneg_right hb (by unfold rho delta; positivity)
    _ ≤ _ := by linarith only [h₂,h₁,h.drift,hp]

theorem ctrl (h : Large n N κ x) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ x) :
    Control n k (lists N) (bits n) κ (delta N) (rho N) (cap N κ) := by
  have hN := h.N_pos
  refine ⟨h.many,hk,?_,h.m_one,h.bits_small,h.floor,h.pos,?_,h.size,
    ?_,?_,h.start,le_rfl,h.slope,?_,h.bonus hk'⟩
  · exact div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  · linarith only [h.small]
  · unfold delta
    positivity
  · unfold rho
    positivity
  · simpa only [pow_one,rho] using
      (h.monomial hk' (by decide : 1+1 ≤ 4)).trans h.drift

end Large
end Ramsey.Transversal.AsymptoticProof
