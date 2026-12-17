module
public import Ramsey.PruneScale.Growth

/-! # A logarithmic correction at the leading constant two -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneScale
open Prune

variable {m L d t : ℕ}

theorem Ready.small_overhead (h : Ready m L) (ht : 512*t*L ≤ m) :
    8 * (5*(m/L+1) + 261*t) * L ≤ 46*m := by
  have hl : 32*L ≤ m := by
    refine le_trans ?_ h.times_log
    have hs := Nat.mul_le_mul_right (2048*L) (show 1 ≤ L+4 by omega)
    omega
  nlinarith only [hl,ht,Nat.div_mul_le_self m L]

theorem refined_room (h : Ready m L) (hk : 32*(Nat.log 2 L + 5) ≤ L)
    (ht : 512*t*L ≤ m) (hd : d*(bits m L+3) ≤ 2*m) :
    entropy m L d + 261*t ≤ 2*m := by
  have hw : 32*(bits m L+3) ≤ 33*L := by
    have := bits_le _ h.eq
    omega
  have he : (5*(m/L+1)+261*t)*(bits m L+3) ≤ 6*m := by
    nlinarith only [h.small_overhead ht,Nat.mul_le_mul_left (5*(m/L+1)+261*t) hw]
  unfold entropy
  apply Nat.le_of_mul_le_mul_right _ (show 0 < bits m L+3 by omega)
  nlinarith only [he,Nat.mul_le_mul_right (bits m L) hd]

theorem refined_window (hf : FiniteGoal) :
    ∀ᶠ m : ℕ in atTop, ∀ d t : ℕ, Nat.log 2 m + 4 ≤ t → 512*t*Nat.log 2 m ≤ m →
      d*(bits m (Nat.log 2 m)+3) ≤ 2*m → failure m d t ≤ (1/2:ℝ)^t := by
  filter_upwards [eventually_ready,log_log_large (16+2*32+5)] with m hm hk
  intro d t h₁ h₂ hd
  have hL : 1 ≤ Nat.log 2 m := (by have := hm.large; omega)
  have hsm : 512*t ≤ m :=
    le_trans (by simpa using Nat.mul_le_mul_left (512*t) hL) h₂
  exact hm.bound hf h₁ hsm (refined_room hm (log_absorbed hL hk) h₂ hd)

def slack (m : ℕ) := m/(512*Nat.log 2 m)

theorem Ready.slack_large (h : Ready m (Nat.log 2 m)) : Nat.log 2 m + 4 ≤ slack m := by
  have hl := h.large
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 512 * Nat.log 2 m)).mpr
  exact (Nat.mul_le_mul_left _ (show 512 * Nat.log 2 m ≤ 2048 * Nat.log 2 m by omega)).trans
    h.times_log

theorem slack_small (m : ℕ) : 512 * slack m * Nat.log 2 m ≤ m := by
  rw [mul_right_comm]
  exact Nat.mul_div_le _ _

theorem corrected_bound (hf : FiniteGoal) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, d*(bits m (Nat.log 2 m)+3) ≤ 2*m →
      failure m d (slack m) ≤ (1/2:ℝ)^(slack m) := by
  filter_upwards [eventually_ready,refined_window hf] with m hm hb
  exact fun d => hb d (slack m) hm.slack_large (slack_small m)

/-- A formulation using floors for both logarithms. -/
theorem floor_bound (hf : FiniteGoal) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      d*(Nat.log 2 m + Nat.log 2 (Nat.log 2 m) + 5) ≤ 2*m →
        failure m d (slack m) ≤ (1/2:ℝ)^(slack m) := by
  filter_upwards [corrected_bound hf] with m hb
  intro d hd
  have hw := bits_le m rfl
  exact hb d ((Nat.mul_le_mul_left _ (by omega)).trans hd)

end Ramsey.PruneScale
