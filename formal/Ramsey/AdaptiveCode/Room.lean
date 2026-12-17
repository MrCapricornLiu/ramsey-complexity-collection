module
public import Ramsey.AdaptiveCode.RoomGoal
public import Ramsey.Asymptotic

/-! # Numerical bounds for the adaptive-code parameters -/
@[expose] public section
noncomputable section
namespace Ramsey.AdaptiveCode

variable {m k r : ℕ}

private theorem ratio_quarter {a d f g t : ℕ} (ha : 0 < a)
    (h : 4*d*(f*g)^t ≤ a^t) :
    (d:ℝ) * ((f:ℝ)*g/a)^t ≤ 1/4 := by
  have hr : (4:ℝ)*d*((f:ℝ)*g)^t ≤ (a:ℝ)^t := by exact_mod_cast h
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem edited_pairs_cost (h : Room m k r) {ℓ E : ℕ}
    (hℓ : ℓ ≤ 2^(1024*r)) (hE : E ≤ 2^(2*m-4096*r+1)) :
    4*E*(k*ℓ)^2 ≤ (2^(m-r))^2 := by
  have hr := h.r_ge
  have hm := h.m_ge
  calc
    _ ≤ 2^2 * 2^(2*m-4096*r+1) * (2^r * 2^(1024*r))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hE)
        (Nat.pow_le_pow_left (Nat.mul_le_mul h.k_pow hℓ) _)
    _ ≤ _ := by
      simp only [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem error_sets_cost (h : Room m k r) {ℓ e s : ℕ}
    (hℓ : ℓ ≤ 2^(1024*r)) (he : e ≤ 2^(m-4096*r)) (hs : s ≤ 2^(1024*r^2)) :
    4*(s*2^k)*(ℓ*e)^(16*r) ≤ (2^(m-r))^(16*r) := by
  have hr := h.r_ge
  have hm := h.m_ge
  have hmargin : 2 + (1024*r^2 + k) ≤ 128*r*(16*r) := by
    nlinarith [h.k_sq]
  calc
    _ ≤ 2^2 * (2^(1024*r^2) * 2^k) * (2^(1024*r) * 2^(m-4096*r))^(16*r) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs))
        (Nat.pow_le_pow_left (Nat.mul_le_mul hℓ he) _)
    _ ≤ _ := by
      simp only [← Nat.pow_mul, ← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ 128*r*(16*r) + (1024*r+(m-4096*r))*(16*r) := Nat.add_le_add_right hmargin _
        _ ≤ _ := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (by omega)

/-- Each of the two union bounds for the row lists costs at most one quarter. -/
theorem Room.cost (h : Room m k r) : RoomCost m k r := by
  intro ℓ e s E hℓ he hs hE
  have hm := h.m_ge
  have ha : 0 < 2^(m-r) := Nat.two_pow_pos _
  refine ⟨ha, hℓ.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_, ?_⟩
  · exact (Nat.mul_le_mul_right (2^(m-r)) h.k_pow).trans_eq
      (by rw [← Nat.pow_add, Nat.add_sub_of_le (show r ≤ m by omega)])
  · have h₁ := ratio_quarter ha (edited_pairs_cost h hℓ hE)
    have h₂ := ratio_quarter ha (error_sets_cost h hℓ he hs)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h₂
    exact (add_le_add h₁ h₂).trans_lt (by norm_num)

private theorem error_quarter (h : Room m k r) :
    totalErr k (32*r) (2^(248*r)) ((2^(64*r) : ℕ) : ℝ) (((2^(256*r))^k : ℕ) : ℝ) ≤ 1/4 := by
  have hr := h.r_ge
  have hk : k ≤ (256*r)^2 := h.k_sq.trans (Nat.pow_le_pow_left (by omega) _)
  have hc := cubeErr_le_exp (b := 256*r) (by omega) hk
  unfold cubeErr at hc
  rw [show 256*r/8 = 32*r by omega, show 256*r-256*r/32 = 248*r by omega,
    show 256*r/4 = 64*r by omega] at hc
  push_cast
  apply hc.trans
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hpow : (2:ℝ)^2 ≤ 2^(32*r) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [Real.add_one_le_exp ((2:ℝ)^(32*r))]

/-- The row lists fit the chosen size, the generators fit the peeling step and
the parameters reduce the single-trial error to the cube estimate. -/
theorem Room.scheme_fit (h : Room m k r) : SchemeFit k r := by
  have hr := h.r_ge
  let ℓ := k*2^(704*r)*(2*2^(256*r))
  have hJ : 2*2^(256*r) ≤ 2^(257*r) := by
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hℓ : ℓ ≤ 2^(1000*r) := calc
    _ ≤ 2^r * 2^(704*r) * 2^(257*r) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h.k_pow) hJ
    _ ≤ _ := by
      simp only [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have hkℓ : k*ℓ ≤ 2^(1024*r) := calc
    _ ≤ 2^r * 2^(1000*r) := Nat.mul_le_mul h.k_pow hℓ
    _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hI : k*2^r + 1 + 1 ≤ 2^(3*r) := by
    have hi : k*2^r ≤ 2^(2*r) := by
      rw [two_mul, Nat.pow_add]
      exact Nat.mul_le_mul_right _ h.k_pow
    have ht : 2^1 ≤ 2^(2*r) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ 2*2^(2*r) := by omega
      _ ≤ _ := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hi : k*2^r + 1 ≤ 2^(3*r) := by omega
  refine ⟨hℓ.trans (Nat.pow_le_pow_right (by decide) (by omega)), hkℓ, ?_, ?_,
    Nat.two_pow_pos _, Nat.pow_le_pow_right (by decide) (by omega),
    hi.trans (Nat.pow_le_pow_right (by decide) (by omega)), Nat.two_pow_pos _, error_quarter h⟩
  · refine (Nat.mul_le_mul_right (2^r) hkℓ).trans ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (Nat.mul_le_mul_right (2^(248*r)) (Nat.mul_le_mul hI hi)).trans ?_
    simp only [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room : RoomGoal := fun _ _ _ h => ⟨h.cost, h.scheme_fit⟩

end Ramsey.AdaptiveCode
