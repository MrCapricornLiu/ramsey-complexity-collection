module
public import Ramsey.Slice.Volume
public import Ramsey.Slice.Obstruction

/-! # The quantitative cost of the diagonal identity -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset Module
namespace Ramsey.Slice
open Parity (K Func)

def scale (m : ℕ) := m / 2^17
def digits (m : ℕ) := Nat.log 2 m + 1
def level (m : ℕ) := scale m / digits m

variable {m d : ℕ}

theorem scale_bounds (hm : 2^24 ≤ m) :
    128 ≤ scale m ∧ 2^17 * scale m ≤ m ∧ m < 2^18 * scale m := by
  unfold scale
  omega

theorem cap (hm : 2^24 ≤ m) : scale m * (level m+1) ≤ m^2 := by
  obtain ⟨_,h,_⟩ := scale_bounds hm
  rw [sq]
  have := Nat.div_le_self (scale m) (digits m)
  unfold level
  exact Nat.mul_le_mul (by omega) (by omega)

theorem term_size (hm : 2^24 ≤ m) (B : Type) [Fintype B]
    (hb : Fintype.card B ≤ (m^2)*(3*m*2)) : (sets B (level m)).card ≤ 2^(4*scale m) := by
  have hd : m ≤ 2^digits m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have h : Fintype.card B+1 ≤ m^4 := by
    have hm' : 7 ≤ m := by omega
    have hs := Nat.mul_le_mul_left (m^3) hm'
    rw [show m^4=m^3*m by ring]
    have hp : 1 ≤ m^3 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [hs,hp,hb]
  apply (sets_crude B _).trans
  calc
    _ ≤ ((2 ^ digits m)^4)^level m := Nat.pow_le_pow_left
      (h.trans (Nat.pow_le_pow_left hd _)) _
    _ = 2^(4*(digits m*level m)) := by rw [← pow_mul,← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))

theorem insufficient (hm : 2^24 ≤ m) (A B : Type) [Fintype A] [Fintype B]
    (ha : Fintype.card A ≤ 1026*scale m) (hb : Fintype.card B ≤ m^2*(3*m*2)) :
    scale m * ((sets A (scale m)).card * (sets B (level m)).card) < 2^(64*scale m) := by
  have hs := (scale_bounds hm).1
  calc
    _ ≤ 2^scale m * (2^(40*scale m)*2^(4*scale m)) :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.mul_le_mul (sets_small A ha) (term_size hm B hb))
    _ < _ := by rw [← pow_add,← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem relative (hm : 2^24 ≤ m) {u s : ℕ}
    (hl : scale m * (level m+1) ≤ d) (hd : u+d/2 ≤ s) :
    m^2 < 2^38 * (Nat.log 2 m+1) * (s-u) := by
  obtain ⟨ha,_,hb⟩ := scale_bounds hm
  have he : scale m < digits m * (level m+1) :=
    Nat.lt_mul_div_succ _ (by unfold digits; omega)
  have hg : scale m ≤ d := le_trans (by rw [Nat.mul_add,Nat.mul_one]; omega) hl
  have hs : d ≤ 4*(s-u) := by omega
  calc
    _ < (2^18 * scale m)^2 := Nat.pow_lt_pow_left hb (by decide)
    _ = 2^36 * (scale m * scale m) := by ring
    _ ≤ 2^36 * (scale m * (digits m * (level m+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he.le)
    _ = 2^36 * digits m * (scale m * (level m+1)) := by ring
    _ ≤ 2^36 * digits m * (4*(s-u)) := Nat.mul_le_mul_left _ (hl.trans hs)
    _ = _ := by unfold digits; ring

end Ramsey.Slice
