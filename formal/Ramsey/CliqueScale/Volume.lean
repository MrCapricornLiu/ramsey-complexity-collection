module
public import Ramsey.CliqueScale.PackingGoal

/-! # Size of a ball in a palette layer -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueScale

variable {k b s j : ℕ}

lemma counting (hj : 0 < j) (n b : ℕ) (h : j*b ≤ n) :
    j^b ≤ n.choose b := by
  induction b generalizing n with
  | zero => simp
  | succ b ih =>
    cases n with
    | zero => exact False.elim (not_lt.mpr h (Nat.mul_pos hj (Nat.succ_pos _)))
    | succ n =>
      rw [Nat.mul_succ] at h
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
      rw [Nat.choose_succ_right_eq,← Nat.choose_mul_succ_eq,pow_succ,mul_assoc]
      exact Nat.mul_le_mul (ih n (by omega)) (by rw [Nat.mul_succ]; exact h)

variable (X : Finset (Fin k))

def small (X : Finset (Fin k)) (s : ℕ) :=
  (range s).biUnion fun i => X.powersetCard i

lemma small_mem {Y : Finset (Fin k)} (h : Y ⊆ X) (hc : Y.card < s) :
    Y ∈ small X s := mem_biUnion.mpr ⟨_,mem_range.mpr hc,mem_powersetCard.mpr ⟨h,rfl⟩⟩

lemma small_size (hk : 0 < k) (hs : 0 < s) (hl : s ≤ k) :
    (small X s).card ≤ k^s := by
  refine card_biUnion_le.trans ?_
  have hX : X.card ≤ k := by simpa using card_le_univ X
  calc
    _ ≤ ∑ _i ∈ range s, k^(s-1) := sum_le_sum fun i hi => by
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hX i).trans
        (Nat.pow_le_pow_right hk (Nat.le_sub_one_of_lt (mem_range.mp hi))))
    _ ≤ k * k^(s-1) := by simp only [sum_const,card_range,smul_eq_mul]; gcongr
    _ = k^s := by rw [← pow_succ', Nat.sub_add_cancel hs]

def ball (X : Finset (Fin k)) (s : ℕ) :=
  ((small X s) ×ˢ (small univ s)).image fun z : Finset (Fin k) × Finset (Fin k) =>
    (X \ z.1) ∪ z.2

lemma ball_size (hk : 0 < k) (hs : 0 < s) (hl : s ≤ k) :
    (ball X s).card ≤ k^(2*s) := by
  refine card_image_le.trans ?_
  rw [card_product,two_mul,pow_add]
  exact Nat.mul_le_mul (small_size X hk hs hl) (small_size _ hk hs hl)

lemma in_ball {Y : Finset (Fin k)} (he : X.card = Y.card) (hl : (X \ Y).card < s) :
    Y ∈ ball X s := by
  have hy : (Y \ X).card < s := by rwa [card_sdiff_comm he.symm]
  refine mem_image.mpr ⟨(X \ Y, Y \ X),mem_product.mpr
    ⟨small_mem _ sdiff_subset hl,small_mem _ (subset_univ _) hy⟩,?_⟩
  dsimp
  ext z
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto

end Ramsey.CliqueScale
