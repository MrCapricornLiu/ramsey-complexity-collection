module
public import Ramsey.Palette.Scale

@[expose] public section

/-! # A common explicit scale for bounded-degree semantic lines -/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

variable {q w t : ℕ}

def cost (q : ℕ) := 2^64 * (q*q)
def rate (q : ℕ) := (1:ℝ) / (64 * cost q)
def exponent (m s q w : ℕ) :=
  rate q ^ w * ((m:ℝ) * s) / (8 * (cost q : ℝ) * w)

theorem rates (hq : 2 ≤ q) :
    2^64 ≤ cost q ∧ 0 < rate q ∧ rate q ≤ 1/4 := by
  have h : 2^64 ≤ cost q := Nat.le_mul_of_pos_right _ (by positivity)
  have h' : 1 ≤ (cost q : ℝ) := by exact_mod_cast (show 1 ≤ cost q by omega)
  unfold rate
  refine ⟨h, by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

theorem Range.semantic_params (h : Range m d s) (ha : a = freeBits m d s)
    (hq : 2 ≤ q) (hw : 1 ≤ w) (hm : 4*cost q*w ≤ m) :
    let t := m*a/(cost q*w)
    2*a ≤ t*w ∧ 2*(q*(q*(t*w))) < m/32*(a/32+1) ∧ 2^64*(t*w) ≤ 3*m*a ∧
      8*rate q*(3*(m:ℝ)*a) ≤ ↑(t*w) ∧ exponent m s q w ≤ rate q^w*t/2 := by
  intro t
  have h₀ : 1 ≤ a := (h.length ha).2.2.2.2.2
  have h₁ := (h.tests ha).2.2.1
  have hc := (rates hq).1
  have hp : 0 < cost q := by omega
  have ht' : 4*a ≤ t := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < cost q*w)).mpr
    exact le_trans (le_of_eq (by ring : 4*a*(cost q*w) = 4*cost q*w*a))
      (Nat.mul_le_mul_right a hm)
  have H₁ : cost q * (t*w) ≤ m*a := by
    rw [Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have H₂ : m*a ≤ 2 * (cost q * (t*w)) := by
    have hL : m*a < cost q*(t*w) + cost q*w := by
      rw [Nat.mul_left_comm]
      exact Nat.lt_div_mul_add (by positivity)
    have hU : cost q*w ≤ cost q*(t*w) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega : 0 < t))
    omega
  have H₃ : m*s ≤ 4*(cost q*(t*w)) := by
    have hms := Nat.mul_le_mul_left m (h.length ha).2.1
    rw [← Nat.mul_assoc, Nat.mul_right_comm] at hms
    omega
  refine ⟨by have := Nat.le_mul_of_pos_right t hw; omega, ?_,?_,?_,?_⟩
  · have H : 2^64*(q*(q*(t*w))) ≤ m*a := by simpa only [cost, Nat.mul_assoc] using H₁
    have := Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 2^23) h.large) h₀
    omega
  · have := (Nat.mul_le_mul_right (t*w) hc).trans H₁
    rw [Nat.mul_assoc 3]
    omega
  · have h₂ : (m:ℝ)*a ≤ 2 * ((cost q:ℝ)*(t*w)) := by exact_mod_cast H₂
    push_cast
    unfold rate
    have : (0:ℝ) < cost q := by exact_mod_cast hp
    field_simp
    nlinarith only [h₂, show 0 ≤ (m:ℝ)*a by positivity]
  · have h₃ : (m:ℝ)*s ≤ 4 * ((cost q:ℝ)*(t*w)) := by exact_mod_cast H₃
    have hr := (rates hq).2.1
    unfold exponent
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ rate q ^ w * (4 * ((cost q:ℝ)*(t*w))) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by ring

end Ramsey.Palette
