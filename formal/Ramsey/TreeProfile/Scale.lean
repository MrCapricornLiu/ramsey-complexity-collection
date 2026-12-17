module
public import Ramsey.TreeProfile.Witness
public import Ramsey.Palette.MaximumNumbers

/-! # Comparing the two integer bounds with the logarithmic scale -/

@[expose] public section
noncomputable section
open Function Finset Filter BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical BigOperators

namespace Ramsey.TreeProfile

variable {m L n h : ℕ}

theorem square_le_exp {d : ℕ} (hd : 4 ≤ d) : d^2 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ 2 d]
    nlinarith

theorem log_product_small (hm : 16 ≤ m) (hh : h^2 ≤ m) {t : ℕ} (ht : t ≤ 6*h+5) :
    (t:ℝ) * Real.logb 2 m ≤ 22 * (m:ℝ) := by
  let d := Nat.log 2 m
  have hd : 4 ≤ d := Nat.le_log_of_pow_le (by decide) hm
  have hd2 : d^2 ≤ m := (square_le_exp hd).trans (Nat.pow_log_le_self _ (by omega))
  have hprod : h*d ≤ m := by
    rcases le_total h d with he | he
    · exact (Nat.mul_le_mul_right _ he).trans (by simpa [pow_two] using hd2)
    · exact (Nat.mul_le_mul_left _ he).trans (by simpa [pow_two] using hh)
  have hdm : d ≤ m := Nat.log_le_self _ _
  have hn : t*(2*d) ≤ 22*m := by
    have hw := Nat.mul_le_mul_right (2*d) ht
    nlinarith
  have hlog := (Maximum.log_window (L := m) (show d = _ from rfl) (by omega)).2
  exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t)).trans (by exact_mod_cast hn)

theorem log_product_large (hm : 16 ≤ m) (hh : m ≤ h^2) {t : ℕ} (ht : t ≤ 6*h+5)
    (hn : h^h ≤ n) : (t:ℝ) * Real.logb 2 m ≤ 22 * Real.logb 2 n := by
  have hp : 1 ≤ h := by
    by_contra! e
    rw [show h = 0 by omega] at hh
    norm_num at hh
    omega
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hp
  have hn' : (0:ℝ) < h := by linarith
  have hlog : Real.logb 2 m ≤ 2 * Real.logb 2 h := by
    have he := (Real.logb_le_logb (show (1:ℝ) < 2 by norm_num)
      hm' (pow_pos hn' 2)).mpr (by exact_mod_cast hh)
    simpa [Real.logb_pow] using he
  have hhp : (0:ℝ) < (h:ℝ)^h := pow_pos hn' _
  have hnn : (h:ℝ)^h ≤ n := by exact_mod_cast hn
  have hw := (Real.logb_le_logb (show (1:ℝ) < 2 by norm_num)
    hhp (hhp.trans_le hnn)).mpr hnn
  rw [Real.logb_pow] at hw
  have htu : (t:ℝ) ≤ 11*(h:ℝ) := by exact_mod_cast (show t ≤ 11*h by omega)
  have hnlog := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) hh'
  calc
    _ ≤ 11*(h:ℝ)*(2*Real.logb 2 h) :=
      mul_le_mul htu hlog (Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (show 1 ≤ m by omega))) (by positivity)
    _ ≤ _ := by linarith

theorem small_lower (hm : 16 ≤ m) (L : ℕ) :
    ∃ p : Names m, Involutive p ∧ p.support.card ≤ L ∧
      ∀ n ∈ costs p, (2:ℝ)^((1/32:ℝ) * smallScale m L) ≤ (n:ℝ) := by
  obtain ⟨p,hi,hs,htree⟩ := tree_witness (by omega : 8 ≤ m) L
  refine ⟨p,hi,hs,?_⟩
  intro n hn
  let t := min L (2^partBits m)
  let h := t/6
  have ht : t ≤ 6*h+5 := by unfold h; omega
  have h₁ := (htree n hn).1
  have h₂ : h^h ≤ n := (htree n hn).2
  have hn' : (0:ℝ) < n := by exact_mod_cast ((Nat.two_pow_pos m).trans_le h₁)
  have hlog : (m:ℝ) ≤ Real.logb 2 n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hn').mpr
    rw [Real.rpow_natCast]
    exact_mod_cast h₁
  apply (Real.le_logb_iff_rpow_le (by norm_num) hn').mp
  change (1/32:ℝ) * ((m:ℝ) + (t:ℝ) * Real.logb 2 m) ≤ _
  rcases le_total (h^2) m with hh | hh
  · linarith [log_product_small hm hh ht,Nat.cast_nonneg (α := ℝ) m]
  · linarith [log_product_large hm hh ht h₂,Nat.cast_nonneg (α := ℝ) m]

end Ramsey.TreeProfile
