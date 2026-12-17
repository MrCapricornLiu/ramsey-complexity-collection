module
public import Ramsey.PruneWeight.Count

/-! # A signed matching witness for all low tests killed on one edge -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneWeight
open Signed Prune

variable {r n t : ℕ} {ω : Bits r n} {f : Side r n → ℝ}

theorem absorb {N a b c : ℕ} (hN : N ≤ 2^a) (h : a + b ≤ c) :
    (N:ℝ) * (1/2:ℝ)^c ≤ (1/2:ℝ)^b := by
  have hs : (N:ℝ) ≤ 2^a := by exact_mod_cast hN
  have hp : (1/2:ℝ)^c ≤ (1/2:ℝ)^(a+b) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  refine (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ N)).trans ?_
  rw [pow_add,← mul_assoc,one_div,inv_pow,← div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hs)

theorem layer_error (hr : r ≤ 2^t) (hf : Low ω t f) {j : ℕ} (hj : j < t) :
    |mass ω f (level r (j+1))| ≤ (1/2:ℝ)^(46*t) := by
  refine (level_mass hf (Nat.succ_pos j) hj).trans (absorb (level_count hr (j+1)) ?_)
  nlinarith

theorem mass_error [NeZero n] (ht : 8 ≤ t) (hr : r ≤ 2^t) (h : Low ω t 1) :
    |mass ω 1 (kept r t) - 1| ≤ 1/2 := by
  rw [mass_levels,sum_range_succ',constant_mass,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range t, (1/2:ℝ)^(46*t) :=
      sum_le_sum fun _ hj => layer_error hr h (mem_range.mp hj)
    _ = (t:ℝ) * (1/2:ℝ)^(46*t) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (1/2:ℝ)^1 := absorb Nat.lt_two_pow_self.le (by omega)
    _ = _ := pow_one _

/-- There are at most 2^(12 t²) crossing pairs. Each pair contributes
at most 2^(-24 t²), uniformly over the test. -/
theorem leaf_error (ht : 8 ≤ t) (hr : r ≤ 2^t) (hf : Low ω t f) (hk : Killed ω f) :
    |mass ω f (kept r t)| ≤ (1/2:ℝ)^(12*t^2) := by
  obtain ⟨e,he,hx⟩ := hk
  rw [killed_mass ω t hx]
  refine le_trans ?_ (absorb (pair_count ht hr) (c:=24*t^2) (by omega))
  refine partition_bound (matchPair e) (boundary_key he) (by positivity) ?_
  rintro ⟨M,N⟩ _ hne
  exact boundary_mass hf ht he hne

theorem witness [NeZero n] (ht : 8 ≤ t) (hr : r ≤ 2^t) (h : Low ω t 1) :
    Witness ω t (weight ω (kept r t)) := by
  constructor
  · have he := (abs_le.mp (mass_error ht hr h)).1
    simp only [mass,Pi.one_apply,one_mul] at he
    linarith
  · intro f hf hk
    have h' := leaf_error ht hr hf hk
    unfold mass at h'
    simp_rw [mul_comm (f _)] at h'
    exact h'.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

theorem result : WeightGoal := by
  intro r n t _ ht hr ω h
  exact ⟨_,witness ht hr h⟩

end Ramsey.PruneWeight
