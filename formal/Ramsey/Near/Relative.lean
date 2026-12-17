module
public import Ramsey.Near.LimitChallenge

/-! # Quantitative relative errors for the near-optimal constructions -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey
namespace Ramsey.Near

variable {m u v n t : ℕ}

theorem attained {S : Set ℕ} (h : ∀ x ∈ S, u ≤ x) (ht : t ∈ S)
    (he : m*t ≤ (m+2^36)*u) : Close m u S := by
  have hl : IsLeast S (sInf S) :=
    ⟨Nat.sInf_mem (show S.Nonempty from ⟨_,ht⟩),fun _ hv => Nat.sInf_le hv⟩
  exact ⟨_,hl,h _ hl.1,(Nat.mul_le_mul_left _ (hl.2 ht)).trans he⟩

theorem overhead (hm : 1 ≤ m) (hu : m^2*(2^m)^2 < 2^32*u)
    (hv : u ≤ v) (hc : 4*(2*m+1)*v ≤ 4*(2*m+1)*u + (3*m).choose 2 * (2^m)^2) :
    m*v ≤ m*u + 2^33*u ∧ m*((3*m*m+1)/2) ≤ 2^33*u := by
  constructor
  · have hh : (3*m).choose 2 ≤ 9*m^2 := by
      apply (Nat.choose_le_sub_pow _ _).trans
      calc
        _ ≤ (3*m)^2 := Nat.pow_le_pow_left (by omega) _
        _ = _ := by ring
    have hb := Nat.mul_le_mul_right ((2^m)^2) hh
    rw [Nat.mul_assoc 9] at hb
    have e (w : ℕ) : 4*(2*m+1)*w = 8*(m*w)+4*w := by ring
    rw [e,e] at hc
    have := Nat.mul_le_mul_left 4 hv
    omega
  have hh : (3*m*m+1)/2 ≤ 2*m^2 := by
    have e : 3*m*m = 3*m^2 := by ring
    have : 1 ≤ m^2 := by exact Nat.one_le_pow _ _ hm
    omega
  have hs : m ≤ (2^m)^2 := Nat.lt_two_pow_self.le.trans
    (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ m * (2*m^2) := Nat.mul_le_mul_left _ hh
    _ = 2*(m^2*m) := by ring
    _ ≤ 2*(m^2*(2^m)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ ≤ _ := by omega

theorem node_error (hu : 0 < u) (hv : m*v ≤ m*u + 2^33*u) (hn : n+1 ≤ 2*v) :
    m*n ≤ (m+2^36)*(2*u-1) := by
  have h := Nat.mul_le_mul_left m hn
  rw [Nat.mul_add,Nat.mul_one,mul_left_comm m 2] at h
  rw [Nat.add_mul,Nat.mul_sub,Nat.mul_one,mul_left_comm m 2]
  have := Nat.mul_le_mul_left m (show 1 ≤ u from hu)
  omega

end Ramsey.Near
