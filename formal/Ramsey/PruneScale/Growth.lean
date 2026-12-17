module
public import Ramsey.PruneScale.Finite

/-! # Integer logarithms and a range of admissible scales -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneScale
open Prune

variable {m L b d t : ℕ}

theorem log_large (A : ℕ) : ∀ᶠ m : ℕ in atTop, A ≤ Nat.log 2 m := by
  filter_upwards [eventually_ge_atTop (2^A)] with m h
  exact Nat.le_log_of_pow_le (by decide) h

theorem log_log_large (A : ℕ) : ∀ᶠ m : ℕ in atTop, A ≤ Nat.log 2 (Nat.log 2 m) := by
  filter_upwards [log_large (2^A)] with m h
  exact Nat.le_log_of_pow_le (by decide) h

theorem cube_le_pow {k : ℕ} (h : 16 ≤ k) : k^3 ≤ 2^k := by
  induction k,h using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    rw [pow_succ (2:ℕ)]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    nlinarith [Nat.mul_le_mul_right (k^2) h,Nat.mul_le_mul_right k h]

structure Ready (m L : ℕ) : Prop where
  eq : L = Nat.log 2 m
  large : 4096 ≤ L
  cube : L^3 ≤ m

theorem eventually_ready : ∀ᶠ m : ℕ in atTop, Ready m (Nat.log 2 m) := by
  filter_upwards [log_large 4096,eventually_ge_atTop 1] with m hL hm
  exact ⟨rfl,hL,(cube_le_pow (by omega)).trans (Nat.pow_log_le_self _ (by omega))⟩

theorem Ready.times_log (h : Ready m L) : (L+4)*(2048*L) ≤ m := by
  apply le_trans _ h.cube
  have hL := h.large
  have h₁ : L+4 ≤ 2*L := by omega
  have h₂ := Nat.mul_le_mul_right (2048*L) h₁
  exact h₂.trans (by nlinarith [Nat.mul_le_mul_right (L^2) hL])

theorem Ready.div_large (h : Ready m L) (hb : 0 < b) (hbL : b ≤ L) :
    L+4 ≤ m/(2048*b) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbL)) h.times_log

theorem Ready.positions (h : Ready m L) (ht : L+4 ≤ t) : 6*m ≤ 2^t := by
  have h₀ : m < 2^(L+1) := by
    rw [h.eq]
    exact Nat.lt_pow_succ_log_self (by decide) _
  calc
    _ ≤ 8*2^(L+1) := Nat.mul_le_mul (by decide) h₀.le
    _ = 2^(L+4) := by rw [show L+4 = 3+(L+1) by omega,pow_add (2:ℕ) 3]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ht

theorem Ready.bound (h : Ready m L) (hf : FiniteGoal)
    (ht : L+4 ≤ t) (hsm : 512*t ≤ m) (hc : entropy m L d + 261*t ≤ 2*m) :
    failure m d t ≤ (1/2:ℝ)^t := by
  have := h.large
  exact finite_bound hf (by omega) (by omega) hsm (h.positions ht) hc

theorem div_small (m : ℕ) (hb : 0 < b) : 512*(m/(2048*b)) ≤ m :=
  (Nat.mul_le_mul_right _ (show 512 ≤ 2048*b by omega)).trans (Nat.mul_div_le _ _)

theorem log_absorbed (hL : 0 < L) {B c : ℕ}
    (hk : 16 + 2*B + c ≤ Nat.log 2 L) :
    B * (Nat.log 2 L + c) ≤ L := by
  let k := Nat.log 2 L
  change 16 + 2*B + c ≤ k at hk
  have he : k^3 ≤ L := (cube_le_pow (by omega)).trans (Nat.pow_log_le_self _ hL.ne')
  calc
    _ ≤ B * (2*k) := Nat.mul_le_mul_left _ (by unfold k; omega)
    _ ≤ k^2 := by nlinarith [Nat.mul_le_mul_right k (show 2*B ≤ k by omega)]
    _ ≤ k^3 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := he

end Ramsey.PruneScale
