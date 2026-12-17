module
public import Ramsey.Exposure.OrbitVertex

/-! # An extension bound for sums over placements -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n k : ℕ} {i : Fin n} {J Y : Site n}

/-- The extra term includes the cost of summing all placements at
each insertion. -/
def overhead (t r k : ℕ) : ℝ := 2*(r:ℝ)*(k+2:ℝ) + bits t * k

theorem one_more (ht : 2 ≤ t) (hi : i ∉ J) (hk : (insert i J).card ≤ k)
    (x : Labels (Fin n) t r) :
    L (insert i J) x ≤
      two (t*((g x (insert i J):ℝ)-g x J) + overhead t r k) * L J x := by
  rw [card_insert_of_notMem hi] at hk
  apply (insert_bound ht hi x).trans
  rw [← mul_assoc,← two_nat]
  apply mul_le_mul_of_nonneg_right _ (L_nn _ _)
  apply (mul_le_mul_of_nonneg_left (tp_le _ _) (nn _)).trans
  rw [← two_add]
  apply mono
  have hg := g_mono x (subset_insert i J)
  rw [Nat.cast_add,Nat.cast_mul (t-1),Nat.cast_sub hg]
  have h₁ : ((2*r*(J.card+2):ℕ):ℝ) ≤ 2*(r:ℝ)*(k+2:ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left (2*r) (show J.card+2 ≤ k+2 by omega)
  have h₂ : ((t-1:ℕ):ℝ)*((g x (insert i J):ℝ)-g x J) ≤
      t*((g x (insert i J):ℝ)-g x J) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t 1)
      (sub_nonneg.mpr (by exact_mod_cast hg))
  have h₃ : bits t * ((J.card+1:ℕ):ℝ) ≤ bits t * k :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (bits_nn t)
  unfold overhead
  linarith only [h₁,h₂,h₃]

theorem extend_bound (ht : 2 ≤ t) (hy : Disjoint J Y) (hk : (J ∪ Y).card ≤ k)
    (x : Labels (Fin n) t r) :
    L (J ∪ Y) x ≤
      two (t*((g x (J ∪ Y):ℝ)-g x J) + Y.card * overhead t r k) * L J x := by
  induction Y using Finset.induction_on with
  | empty => simp [two_zero]
  | @insert i Y hi ih =>
    obtain ⟨he,hd⟩ := disjoint_insert_right.mp hy
    have ha : i ∉ J ∪ Y := by simp [he,hi]
    rw [union_insert] at hk ⊢
    have h := ih hd ((card_le_card (subset_insert i _)).trans hk)
    apply (one_more ht ha hk x).trans
    apply (mul_le_mul_of_nonneg_left h (nn _)).trans
    rw [← mul_assoc,← two_add,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    apply le_of_eq
    congr 2
    ring

end Ramsey.Exposure
