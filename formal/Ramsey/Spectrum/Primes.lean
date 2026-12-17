module
public import Ramsey.Spectrum.List
public import Ramsey.Spectrum.Many
public import Ramsey.Spectrum.Cap
public import Ramsey.Spectrum.Solution

/-! # There are enough distinct primes, and the list can be chosen arbitrarily -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Spectrum

theorem room {b : ℕ} (hb : 1024 ≤ b) :
    2^(b/4) * (b-1) + b ≤ 2^(b-1) := by
  have h : b ≤ 2^(b/4) := by
    have hh := log_small hb
    exact (Nat.lt_pow_succ_log_self (b:=2) (by decide) b).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2^(b/4) * 2^(b/4) + 2^(b/4) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (by omega)) h
    _ ≤ 2^(b/4) * 2^(b/4) + 2^(b/4) * 2^(b/4) := by
      gcongr; exact Nat.le_mul_of_pos_right _ (by positivity)
    _ = 2^(b/4+b/4+1) := by rw [pow_succ,pow_add,mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem supply {b : ℕ} (hb : 1024 ≤ b) :
    dim b (b/32) ≤ (Nat.primesLE (2^(b-1))).card := by
  have hd : dim b (b/32) ≤ 2^(b/4) := by
    rw [← card_ball]
    simpa [ball] using card_small_subsets (univ : Finset (Fin b))
  rw [Nat.primesLE_card_eq_primeCounting]
  apply hd.trans
  have ht : (1:ℝ) < 2^(b-1) := one_lt_pow₀ (by norm_num) (by omega)
  have hh := Chebyshev.pi_ge (2^(b-1))
  push_cast at hh
  suffices hu : (2:ℝ)^(b/4) ≤ Nat.primeCounting (2^(b-1)) by exact_mod_cast hu
  refine le_trans ?_ hh
  rw [le_div_iff₀ (Real.log_pos ht),le_sub_iff_add_le]
  have hlog : Real.log ((2:ℝ)^(b-1)+1) ≤ (b:ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have he : (2:ℝ)^b = 2^(b-1) * 2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    linarith
  rw [Real.log_pow]
  apply le_trans (add_le_add_right hlog _)
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  exact_mod_cast room hb

theorem criterion {b : ℕ} {P : Finset ℕ} (hp : PrimeList b P) (F : Type) [Field F] :
    (∀ d ∈ P, (d:F) ≠ 0) ↔ ringChar F ∉ P := by
  constructor
  · exact fun h hm => h _ hm (CharP.cast_eq_zero F (ringChar F))
  intro h d hd he
  have hdv := (CharP.cast_eq_zero_iff F (ringChar F) d).mp he
  rcases (Nat.dvd_prime (hp d hd).1).mp hdv with h1|h2
  · have eq := CharP.cast_eq_zero F (ringChar F)
    simp [h1] at eq
  exact h (h2.symm ▸ hd)

theorem prime_solution : PrimeGoal := by
  intro b hb
  obtain ⟨n,hn,hfit⟩ := many_solution b hb
  let t := min n (dim b (b/32))
  refine ⟨t,?_,?_,?_⟩
  · unfold t
    rcases le_total n (dim b (b/32)) with h|h
    · rw [min_eq_left h]; exact hn
    · rw [min_eq_right h]; exact Nat.le_mul_of_pos_left _ (by positivity)
  · obtain ⟨P,hP,hc⟩ := exists_subset_card_eq ((min_le_right n _).trans (supply hb))
    refine ⟨P,hc,fun p hp => ⟨(Nat.mem_primesLE.mp (hP hp)).2,?_⟩⟩
    exact lt_of_le_of_lt ((Nat.mem_primesLE.mp (hP hp)).1)
      (Nat.pow_lt_pow_right (by decide) (by omega))
  intro P hs hp m a e p hi i j hij
  have fits := hfit P (hs.trans (min_le_left _ _)) (fun d hd =>
    ⟨(hp _ hd).1.pos,(hp _ hd).2⟩)
  obtain ⟨A,g,h,he⟩ := prefix_solution m a b P (by omega) fits e p hi i j hij
  exact ⟨A,g,h,fun F _ => (he F).trans (criterion hp F)⟩

end Ramsey.Spectrum
