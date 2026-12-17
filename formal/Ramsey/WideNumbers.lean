module
public import Ramsey.DepthLift

@[expose] public section

/-! # Explicit size bounds for semantic depth four

Choose the number `t` of factors in each approximation so that the degree
bound `t * w` is within a factor of two of `m ^ 2 / 2 ^ 70` at every allowed width.
-/

noncomputable section
namespace Ramsey.Parity

/-- A common numerical profile for the selector formula and either
of the two ordinary binary clique problems. -/
def WideProfile {σ : Type} (m b : ℕ) (L : Set (Point σ) → Prop) : Prop :=
  ∀ w t : ℕ, ∀ z : ℝ, 1 ≤ w → 2*m+1 ≤ 2*(t*w) → 6*(t*w) < threshold b →
    2^64*(t*w) ≤ 3*m*b → 0 < z → z ≤ 1/4 →
    8*z*(3*(m:ℝ)^2 + 1) ≤ ↑(t*w) →
    ∀ s n, DepthFour L w s n → Real.exp (z^w*t/2) ≤ 4*(s:ℝ)

private theorem wide_rounding {m w : ℕ} (hm : 2 ^ 73 ≤ m) (hw : 1 ≤ w) (hw' : w ≤ m) :
    let t := m ^ 2 / (2 ^ 70 * w)
    m ^ 2 ≤ 2 ^ 71 * (t * w) ∧ 2 ^ 70 * (t * w) ≤ m ^ 2 := by
  intro t
  have hsq : 2 ^ 73 * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm
  have hlt : m ^ 2 < 2 ^ 70 * (t * w) + 2 ^ 70 * w := by
    rw [Nat.mul_left_comm]
    exact Nat.lt_div_mul_add (by positivity)
  refine ⟨by omega, ?_⟩
  rw [Nat.mul_left_comm]
  exact Nat.div_mul_le_self _ _

/-- The explicit estimate keeps the dependence on the width `w`. -/
theorem WideProfile.explicit {m w s n : ℕ} {σ : Type} {L : Set (Point σ) → Prop}
    (h : WideProfile m (m / 8) L)
    (hm : 2 ^ 73 ≤ m) (hw : 1 ≤ w) (hw' : w ≤ m)
    (π : DepthFour L w s n) :
    Real.exp ((m : ℝ) ^ 2 / ((w : ℝ) * 2 ^ (72 + 77 * w))) ≤ 4 * (s : ℝ) := by
  let t := m ^ 2 / (2 ^ 70 * w)
  obtain ⟨hlo, hhi⟩ : m ^ 2 ≤ 2 ^ 71 * (t * w) ∧ 2 ^ 70 * (t * w) ≤ m ^ 2 :=
    wide_rounding hm hw hw'
  have hsq : 2 ^ 73 * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm
  have hdeg : 2 * m + 1 ≤ 2 * (t * w) := by omega
  have hth : 6 * (t * w) < threshold (m / 8) := by
    have hx : m ≤ 128 * (m / 8 / 8) := by omega
    have hy : m ≤ 256 * (m / 8 / 32 + 1) := by omega
    have ht : m ^ 2 ≤ 32768 * threshold (m / 8) := by
      unfold threshold
      nlinarith only [Nat.mul_le_mul hx hy]
    omega
  have hj : 2 ^ 64 * (t * w) ≤ 3 * m * (m / 8) := by
    have hb : m ≤ 16 * (m / 8) := by omega
    nlinarith only [hhi, Nat.mul_le_mul_left m hb, Nat.zero_le (t * w)]
  have hr : (m : ℝ) ^ 2 ≤ 2 ^ 71 * (↑(t * w) : ℝ) := by exact_mod_cast hlo
  have ht : 8 * (1 / 2 ^ 77 : ℝ) * (3 * (m : ℝ) ^ 2 + 1) ≤ ↑(t * w) := by
    have hone : 1 ≤ (m : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ m ^ 2 by omega)
    linarith only [hr, hone]
  refine (Real.exp_le_exp.mpr ?_).trans
    (h w t (1 / 2 ^ 77) hw hdeg hth hj (by positivity) (by norm_num) ht s n π)
  rw [div_le_iff₀ (by positivity)]
  refine hr.trans (le_of_eq ?_)
  rw [Nat.cast_mul, div_pow, one_pow, ← pow_mul, pow_add]
  field_simp

/-- Widths up to `log₂ m / 156` still give an exponent of order `m ^ (3/2)`. -/
theorem WideProfile.growing {m w s n : ℕ} {σ : Type} {L : Set (Point σ) → Prop}
    (h : WideProfile m (m / 8) L)
    (hm : 2 ^ 73 ≤ m) (hw : 1 ≤ w) (hw' : 2 ^ (156 * w) ≤ m)
    (π : DepthFour L w s n) :
    Real.exp ((m : ℝ) * Real.sqrt m / 2 ^ 72) ≤ 4 * (s : ℝ) := by
  have hpow : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
  have hwm : w ≤ m := hpow.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hw')
  have hs : (w : ℝ) * 2 ^ (77 * w) ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    have hsq : (w * 2 ^ (77 * w)) ^ 2 ≤ m := by
      refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hpow) 2).trans ?_
      rw [← pow_add, ← pow_mul, show (w + 77 * w) * 2 = 156 * w by omega]
      exact hw'
    exact_mod_cast hsq
  refine (Real.exp_le_exp.mpr ?_).trans (h.explicit hm hw hwm π)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  calc
    _ = (m : ℝ) * Real.sqrt m * ((w : ℝ) * 2 ^ (77 * w)) * 2 ^ 72 := by ring
    _ ≤ (m : ℝ) * Real.sqrt m * Real.sqrt m * 2 ^ 72 := by gcongr
    _ = (m : ℝ) ^ 2 * 2 ^ 72 := by
      rw [mul_assoc (m : ℝ), ← sq, Real.sq_sqrt (by positivity), ← sq]

theorem WideBounds.explicit {m w s n : ℕ} {g : RG m} (h : WideBounds m (m / 8) g)
    (hm : 2 ^ 73 ≤ m) (hw : 1 ≤ w) (hw' : w ≤ m)
    (π : DepthFour (leaf (Positions m) g) w s n) :
    Real.exp ((m : ℝ) ^ 2 / ((w : ℝ) * 2 ^ (72 + 77 * w))) ≤ 4 * (s : ℝ) :=
  WideProfile.explicit (L := leaf (Positions m) g) (m := m) h hm hw hw' π

theorem WideBounds.growing {m w s n : ℕ} {g : RG m} (h : WideBounds m (m / 8) g)
    (hm : 2 ^ 73 ≤ m) (hw : 1 ≤ w) (hw' : 2 ^ (156 * w) ≤ m)
    (π : DepthFour (leaf (Positions m) g) w s n) :
    Real.exp ((m : ℝ) * Real.sqrt m / 2 ^ 72) ≤ 4 * (s : ℝ) :=
  WideProfile.growing (L := leaf (Positions m) g) (m := m) h hm hw hw' π

end Ramsey.Parity
