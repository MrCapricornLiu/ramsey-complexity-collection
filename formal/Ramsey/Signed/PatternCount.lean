module
public import Ramsey.Signed.Patterns

/-! # Simultaneous counts for all patterns on all subsystems -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n κ : ℕ} {ω : Bits r n}

def normCount (ω : Bits r n) (E : Finset (Edge r)) (S : Finset (Port r)) : ℝ :=
  2^(S.card.choose 2) * 𝔼 U, mark (Fits ω E S U)

theorem normCount_step [NeZero n] (ω : Bits r n) (E : Finset (Edge r)) {i : Port r}
    {S : Finset (Port r)} (hi : i ∉ S) :
    normCount ω E (insert i S) =
      2^(S.card.choose 2) *
        𝔼 U, mark (Fits ω E S U) * (2^S.card * 𝔼 x, mark (Links ω i S U (target E i) x)) := by
  rw [normCount,card_insert_of_notMem hi,show (2:ℕ) = Nat.succ 1 by decide,
    Nat.choose_succ_succ,Nat.choose_one_right,pow_add,mul_comm ((2:ℝ)^S.card),mul_assoc]
  congr 1
  rw [avg_update i,mul_expect]
  apply expect_congr rfl
  intro U _
  simp only [fits_update hi,mark_and,← mul_expect]
  ring

theorem Neighbor.normCount_step [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    (E : Finset (Edge r)) {i : Port r} {S : Finset (Port r)} (hi : i ∉ S) :
    |normCount ω E (insert i S) - normCount ω E S| ≤ normCount ω E S * tiny κ 256 := by
  rw [Ramsey.Signed.normCount_step ω E hi,normCount,← mul_sub,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<2^(S.card.choose 2)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← expect_sub_distrib,expect_mul]
  apply le_trans (avg_abs _)
  apply expect_le_expect
  intro U _
  rw [← mul_sub_one,abs_mul,abs_of_nonneg (mark_nonneg _)]
  exact mul_le_mul_of_nonneg_left (nbr.estimate s i S hi U _) (mark_nonneg _)

theorem Neighbor.normCount_bounds [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    (E : Finset (Edge r)) (S : Finset (Port r)) :
    (1-tiny κ 256)^S.card ≤ normCount ω E S ∧ normCount ω E S ≤ (1+tiny κ 256)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [normCount,Fits]
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,pow_succ]
    have hh := abs_le.mp (nbr.normCount_step s E hi)
    constructor
    · apply le_trans (mul_le_mul_of_nonneg_right ih.1 (sub_nonneg.mpr (s.tiny_bounded _)))
      linarith
    · apply le_trans _ (mul_le_mul_of_nonneg_right ih.2
        (add_nonneg zero_le_one (s.tiny_pos _).le))
      linarith

end

section
variable {r n κ : ℕ} {ω : Bits r n}

theorem Neighbor.normCount_close [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    (E : Finset (Edge r)) (S : Finset (Port r)) :
    |normCount ω E S - 1| ≤ tiny κ 128 := by
  obtain ⟨hl,hu⟩ := nbr.normCount_bounds s E S
  have ht : S.card ≤ 2*r := by simpa [Port] using card_le_univ S
  rw [abs_le]
  constructor
  · have hh := one_add_mul_le_pow (show -2 ≤ -tiny κ 256 by
      linarith [s.tiny_bounded 256]) S.card
    rw [← sub_eq_add_neg] at hh
    have hs : (S.card:ℝ) ≤ 2*r := by exact_mod_cast ht
    have hd : (S.card:ℝ) * tiny κ 256 ≤ tiny κ 128 :=
      s.spend (a:=2) (by nlinarith [s.rr,s.k2]) (by decide)
    linarith
  · linarith [s.power_small ht (show 128+2 ≤ 256 by decide)]

def patternProb (ω : Bits r n) (A B : Finset (Fin r)) (E : Finset (Edge r)) : ℝ :=
  𝔼 X, 𝔼 Y, mark (Pattern ω A B E X Y)

def pairScale (k : ℕ) : ℝ := (2:ℝ)^(k.choose 2)

theorem pairScale_pos (k : ℕ) : 0 < pairScale k := by unfold pairScale; positivity

theorem Neighbor.pattern_close [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    (A B : Finset (Fin r)) (E : Finset (Edge r)) :
    |pairScale (A.card+B.card) * patternProb ω A B E - 1| ≤ tiny κ 128 := by
  have hc := nbr.normCount_close s E (selected A B)
  rw [normCount,selected_card,avg_both] at hc
  simp_rw [fits_iff] at hc
  exact hc

theorem Neighbor.pattern_pos [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    (A B : Finset (Fin r)) (E : Finset (Edge r)) : 0 < patternProb ω A B E := by
  apply pos_of_mul_pos_right _ (pairScale_pos (A.card+B.card)).le
  linarith [(abs_le.mp (nbr.pattern_close s A B E)).1, s.small (a:=128) (by decide)]

end

section
variable {r n κ : ℕ} {ω : Bits r n}

theorem choose_growth (m t L : ℕ) (h : m+t ≤ L) :
    (m+t).choose 2 ≤ t*L + m.choose 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hh : (m+t+1).choose 2 = (m+t) + (m+t).choose 2 := by
      rw [show (2:ℕ) = Nat.succ 1 by decide,Nat.choose_succ_succ,Nat.choose_one_right]
    rw [← Nat.add_assoc,hh,Nat.succ_mul]
    specialize ih (by omega)
    omega

theorem pairScale_growth (s : Scale r n κ) {m k t : ℕ}
    (he : m+2*t = k) (hk : k ≤ 2*r) :
    pairScale k ≤ ((κ:ℝ)^4)^t * pairScale m := by
  have hc := choose_growth m (2*t) (2*r) (he ▸ hk)
  rw [he, show 2*t*(2*r) = r*(4*t) by ring] at hc
  unfold pairScale
  apply le_trans (pow_le_pow_right₀ (by norm_num) hc)
  rw [pow_add,pow_mul,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) s.twor _) _) (by positivity)

theorem relative_compare {x y z : ℝ} (hz : 0 ≤ z) (hs : z ≤ 1/64)
    (hx : |x - 1| ≤ z) (hy : |y - 1| ≤ z) : x ≤ (1+4*z)*y := by
  have h₁ := (abs_le.mp hx).2
  have h₂ := (abs_le.mp hy).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (show 1-z ≤ y by linarith) (by positivity))
  nlinarith

theorem Neighbor.count_ratio [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    (A B A' B' : Finset (Fin r)) (E E' : Finset (Edge r)) :
    pairScale (A'.card+B'.card) * patternProb ω A' B' E' ≤
      (1+tiny κ 64) * (pairScale (A.card+B.card) * patternProb ω A B E) := by
  apply le_trans (relative_compare (s.tiny_pos _).le (s.small (by decide))
    (nbr.pattern_close s A' B' E') (nbr.pattern_close s A B E))
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (s.coeff (by linarith [s.k64]) (by decide)))
    (mul_nonneg (pairScale_pos _).le (nbr.pattern_pos s _ _ _).le)

theorem Neighbor.pattern_ratio [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    (A B : Finset (Fin r)) (E E' : Finset (Edge r)) :
    patternProb ω A B E' ≤ (1+tiny κ 64) * patternProb ω A B E := by
  apply le_of_mul_le_mul_left _ (pairScale_pos (A.card+B.card))
  rw [mul_left_comm _ (1+_)]
  exact nbr.count_ratio s _ _ _ _ _ _

end

section
variable {r n κ : ℕ} {ω : Bits r n}

theorem row_limit (A : Finset (Fin r)) : A.card ≤ r := by simpa using card_le_univ A

theorem Neighbor.shrink [NeZero n] (nbr : Neighbor ω κ) (s : Scale r n κ)
    {A B A' B' : Finset (Fin r)} {t : ℕ} (he : A'.card+B'.card+2*t = A.card+B.card)
    (E E' : Finset (Edge r)) :
    patternProb ω A' B' E' ≤ 2 * (((κ:ℝ)^4)^t * patternProb ω A B E) := by
  have hc := pairScale_growth s he (by have := row_limit A; have := row_limit B; omega)
  have ha : 1 + tiny κ 64 ≤ 2 := by linarith [s.tiny_bounded 64]
  apply le_of_mul_le_mul_left _ (pairScale_pos (A'.card+B'.card))
  apply le_trans (nbr.count_ratio s A B A' B' E E')
  apply le_trans (mul_le_mul ha (mul_le_mul_of_nonneg_right hc (nbr.pattern_pos s A B E).le)
    (mul_nonneg (pairScale_pos _).le (nbr.pattern_pos s A B E).le) (by norm_num))
  exact le_of_eq (by ring)

end


end Ramsey.Signed
