module
public import Ramsey.AdaptiveCode.ViewGoal

/-! # Passing from a real exponent to integer code parameters -/
@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.AdaptiveCode

variable {ε : ℝ} {m n r : ℕ}

structure ScaleOK (ε : ℝ) (m r : ℕ) : Prop extends Room m (3*m) r where
  pos : 0 < rate ε
  lo : rate ε * m ≤ r
  hi : 4096*(r:ℝ) ≤ ε*m

private lemma square_exp {n : ℕ} (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ _ n]
    nlinarith

lemma scaleOK (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ScaleOK ε m (scale ε m) := by
  have hp : 0 < rate ε := by unfold rate; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt ((16 + 3/rate ε) / rate ε)
  filter_upwards [eventually_ge_atTop M] with m hm
  have h : 16 + 3/rate ε < rate ε * m := by
    rw [mul_comm,← div_lt_iff₀ hp]
    exact hM.trans_le (by exact_mod_cast hm)
  let r := scale ε m
  have hx : 16 < rate ε * m := by linarith [show 0 < 3/rate ε by positivity]
  have hl : rate ε * m ≤ r := by
    have hy : ε/4096*m < (r:ℝ)+1 := Nat.lt_floor_add_one _
    unfold rate at *
    linarith
  have hr : 16 ≤ r := by exact_mod_cast (hx.trans_le hl).le
  have hu : 4096*(r:ℝ) ≤ ε*m := by
    have hy : (r:ℝ) ≤ ε/4096*m := Nat.floor_le (by positivity)
    linarith
  have hmr : 4096*r ≤ m := by
    exact_mod_cast (show 4096*(r:ℝ) ≤ m by nlinarith)
  have hs : 3*m ≤ r^2 := by
    have h₁ := (div_lt_iff₀ hp).mp (show 3/rate ε < (r:ℝ) by linarith)
    have h₂ : 3*(m:ℝ) ≤ (r:ℝ)^2 := calc
      _ ≤ (r*rate ε)*m := mul_le_mul_of_nonneg_right h₁.le (by positivity)
      _ = r*(rate ε*m) := by ring
      _ ≤ (r:ℝ)^2 := by rw [sq]; gcongr
    exact_mod_cast h₂
  exact ⟨⟨hr,hmr,hs,hs.trans (square_exp (by omega))⟩,hp,hl,hu⟩

lemma pow_budget (hn : n = 2^m) {x : ℝ} (hx : (m:ℝ)*x ≤ r) :
    (n:ℝ)^x ≤ ((2^r:ℕ):ℝ) := by
  rw [hn]
  push_cast
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← rpow_natCast _ r]
  exact rpow_le_rpow_of_exponent_le (by norm_num) hx

namespace ScaleOK

lemma loss (h : ScaleOK ε m r) (hn : n = 2^m) :
    2 * (n:ℝ)^(2-ε) ≤ ((2^(2*m-4096*r+1):ℕ):ℝ) := by
  have hu := h.hi
  have hm := h.m_ge
  rw [pow_succ,Nat.cast_mul,mul_comm,Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_right (pow_budget hn ?_) (by norm_num)
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

lemma err (h : ScaleOK ε m r) (hn : n = 2^m) :
    (n:ℝ)^(1-ε) ≤ ((2^(m-4096*r):ℕ):ℝ) := by
  apply pow_budget hn
  rw [Nat.cast_sub h.m_ge]
  push_cast
  linarith [h.hi]

lemma ranks (h : ScaleOK ε m r) (hn : n = 2^m) :
    (n:ℝ)^(rate ε) ≤ ((2^r:ℕ):ℝ) :=
  pow_budget hn ((mul_comm _ _).le.trans h.lo)

lemma rows (h : ScaleOK ε m r) :
    rate ε * ((3*m:ℕ):ℝ) ≤ ((16*r:ℕ):ℝ) := by
  push_cast
  linarith [h.lo,show 0 ≤ (r:ℝ) by positivity]

lemma count (h : ScaleOK ε m r) (hn : n = 2^m) :
    (n:ℝ)^(rate ε^2 * ((3*m:ℕ):ℝ)) ≤ ((2^(1024*r^2):ℕ):ℝ) := by
  apply pow_budget hn
  have hp := h.pos
  push_cast
  nlinarith [pow_le_pow_left₀ (by positivity) h.lo 2,sq_nonneg (r:ℝ)]

end ScaleOK
end Ramsey.AdaptiveCode
