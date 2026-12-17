module
public import Ramsey.Palette.Initial
public import Ramsey.Palette.Pack

@[expose] public section

/-! # Matching the number of free coordinates to the support bound -/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

variable {g : RG m} {e : Fin b ⊕ Fin a ≃ Fin m} {σ : Vert a → Vert d}

/-- The number of parts is between m/16 and m/8. -/
def partBits (m : ℕ) := Nat.log 2 (m/8)

/-- Use at most half as many pairs of names as there are movable vertices. -/
def freeBits (m d s : ℕ) := min (s-1) (m-d)

structure Range (m d s : ℕ) : Prop where
  large : 2^23 ≤ m
  digits : 20 ≤ d
  lo : 8 * 2^d ≤ m
  hi : m < 16 * 2^d
  move : 2*d+1 ≤ s
  room : s ≤ m

theorem Range.of_limit {L : ℕ} (hm : 2^23 ≤ m) (hl : 2^(2*partBits m + 1) ≤ L)
    (hl' : L ≤ 2^m) : Range m (partBits m) (Nat.log 2 L) := by
  have h₁ := Nat.pow_log_le_self 2 (show m/8 ≠ 0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m/8)
  rw [pow_succ] at h₂
  refine ⟨hm, Nat.le_log_of_pow_le (by decide) (by omega), ?_, ?_,
    Nat.le_log_of_pow_le (by decide) hl, ?_⟩
  · unfold partBits; omega
  · unfold partBits; omega
  · exact (Nat.log_mono_right (b := 2) hl').trans_eq (Nat.log_pow (by decide) _)

theorem Range.fit (h : Range m d s) : d ≤ m ∧ 2^d+1 ≤ 3*m ∧ 2*(2^d)+d ≤ m := by
  have := h.lo
  have := Nat.lt_two_pow_self (n := d)
  omega

theorem Range.small (h : Range m d s) : m ≤ 2^s ∧ 3*m ≤ 2^(freeBits m d s) := by
  have h₁ : 3*m ≤ 2^(d+6) := by
    rw [pow_add]
    have := h.hi
    omega
  have := h.digits
  have := h.move
  have := h.room
  have h₂ : d+6 ≤ freeBits m d s := by
    unfold freeBits
    have := h.lo
    have := Nat.lt_two_pow_self (n := d)
    omega
  exact ⟨(show m ≤ 3*m by omega).trans (h₁.trans (Nat.pow_le_pow_right (by decide) (by omega))),
    h₁.trans (Nat.pow_le_pow_right (by decide) h₂)⟩

theorem Range.length (h : Range m d s) (ha : a = freeBits m d s) :
    2*d ≤ a ∧ s ≤ 2*a ∧ a+1 ≤ s ∧ d ≤ m-a ∧ a ≤ m ∧ 1 ≤ a := by
  have := h.lo
  have := h.move
  have := h.room
  have := h.digits
  have := Nat.lt_two_pow_self (n := d)
  unfold freeBits at ha
  omega

theorem Range.tests (h : Range m d s) (ha : a = freeBits m d s) :
    3 ≤ m/32 ∧ 2*(m/32) ≤ 2^d+1 ∧
    m*a ≤ 2048*((m/32)*(a/32+1)) ∧
    m*s ≤ 4096*((m/32)*(a/32+1)) := by
  have := h.large
  have := h.hi
  have hmn : m*a ≤ 2048*((m/32)*(a/32+1)) := by
    have h₁ : m ≤ 64*(m/32) := by omega
    have h₂ : a ≤ 32*(a/32+1) := by omega
    exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)
  have hms := Nat.mul_le_mul_left m (h.length ha).2.1
  rw [← Nat.mul_assoc, Nat.mul_right_comm] at hms
  exact ⟨by omega,by omega,hmn,by omega⟩

theorem Range.affine_params (h : Range m d s) (ha : a = freeBits m d s) :
    let t := m*a/2^15
    let z := (1:ℝ)/2^21
    2*a ≤ t ∧ 3*t+2 < (m/32)*(a/32+1) ∧ 8*z*(3*(m:ℝ)*a) ≤ t ∧
      (m:ℝ)*s/2^39 ≤ z*t/2 := by
  intro t z
  have h₁ := (h.tests ha).2.2.1
  have h₂ := Nat.mul_le_mul_right a h.large
  have h₃ : 1 ≤ a := (h.length ha).2.2.2.2.2
  have h₄ : m*a ≤ 2^16*t := by unfold t; omega
  have h₅ : m*s ≤ 2^17*t := by
    have hv := Nat.mul_le_mul_left m (h.length ha).2.1
    rw [← Nat.mul_assoc, Nat.mul_right_comm] at hv
    omega
  refine ⟨by unfold t; omega, by unfold t; omega, ?_, ?_⟩
  · have hm : (m:ℝ)*a ≤ 2^16*(t:ℝ) := by exact_mod_cast h₄
    unfold z
    linarith only [hm, Nat.cast_nonneg (α := ℝ) t]
  · have hm : (m:ℝ)*s ≤ 2^17*(t:ℝ) := by exact_mod_cast h₅
    unfold z
    linarith only [hm]

end Ramsey.Palette
