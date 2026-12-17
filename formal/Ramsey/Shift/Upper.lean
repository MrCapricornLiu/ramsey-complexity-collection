module
public import Ramsey.Shift.Detect

/-! # Finite cost of packing all columns into a rectangular grid -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Shift

def width (n : ℕ) := Nat.log 2 n / 3 + 1

theorem slots {n : ℕ} (hn : 1 ≤ n) :
    n < (2^width n)^3 ∧ (2^width n)^3 ≤ 8*n := by
  rw [← pow_mul]
  constructor
  · exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) n)
      (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  calc
    _ ≤ 2^(3 + Nat.log 2 n) := Nat.pow_le_pow_right (by decide) (by unfold width; omega)
    _ ≤ 8*n := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

theorem upper : Upper := by
  intro I J X _ _ C hc hj
  let u := width (Fintype.card J)
  let q := 2^u
  let h := Fintype.card I/u + 1
  have hg : Fintype.card (Grid q) = q^3 := by simp [Grid]; ring
  have ho : Fintype.card (Output q) = 4*q^3 := by simp [Output]; ring
  have hs := slots hj
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=J) (β:=Grid q) (by rw [hg]; exact hs.1.le)
  obtain ⟨p⟩ := Embedding.nonempty_of_card_le (α:=I) (β:=Fin h × Fin u) (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
    exact (Nat.lt_mul_div_succ _ (by unfold u width; omega)).le)
  let φ : (Fin u → Bool) ≃ Fin q := Fintype.equivFinOfCardEq (by simp [q])
  refine ⟨_,measure (parabola e) (split hc p φ),?_⟩
  rw [ho,Fintype.card_fin]
  calc
    _ ≤ h * (4 * (8 * Fintype.card J)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs.2)
    _ = 32 * Fintype.card J * h := by ring

end Ramsey.Shift
