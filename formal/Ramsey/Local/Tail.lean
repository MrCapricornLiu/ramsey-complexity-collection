module
public import Ramsey.Local.Model

@[expose] public section

/-! # A binomial lower tail for the squarefree monomial count

Give each selected coordinate weight `exp (-t - t²/2)` and each unselected
coordinate weight `exp (t - t²/2)`. Their sum is at most two, while a set of
size at most `r` receives weight at least `exp ((m-r)²/m)` for `t = (m-r)/m`.
-/

noncomputable section
open Finset

namespace Ramsey.Local

private theorem weight_sum (t : ℝ) :
    Real.exp (-t - t^2/2) + Real.exp (t - t^2/2) ≤ 2 := by
  rw [Real.exp_sub, Real.exp_sub, ← add_div, div_le_iff₀ (Real.exp_pos _)]
  have h := Real.cosh_le_exp_half_sq t
  rw [Real.cosh_eq] at h
  linarith

private theorem weighted_ball {σ : Type} [DecidableEq σ] (u : Finset σ)
    {m r : ℕ} (hu : u.card = 2*m) (hm : 1 ≤ m) (hr : r ≤ m)
    {B : ℝ} (hB : 0 < B) (ht : (m:ℝ) * Real.log B ≤ ((m:ℝ) - r)^2) :
    B * ((u.powerset.filter (fun s => s.card ≤ r)).card : ℝ) ≤ 2^(2*m) := by
  let t := ((m:ℝ) - r) / m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht' : 0 ≤ t := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hr)) hm'.le
  let a := Real.exp (-t - t^2/2)
  let b := Real.exp (t - t^2/2)
  let A := u.powerset.filter (fun s => s.card ≤ r)
  calc
    _ = ∑ _s ∈ A, B := by simp [A, mul_comm]
    _ ≤ ∑ s ∈ A, a^s.card * b^(u \ s).card := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hsub, hsr⟩ := mem_filter.mp hs
      have hs' := mem_powerset.mp hsub
      have hsr' : (s.card:ℝ) ≤ r := by exact_mod_cast hsr
      dsimp only [a, b]
      rw [card_sdiff_of_subset hs', ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_add, ← Real.log_le_iff_le_exp hB, Nat.cast_sub (card_le_card hs'), hu]
      push_cast
      calc
        _ ≤ ((m:ℝ) - r)^2 / m := by rwa [le_div_iff₀ hm', mul_comm]
        _ = 2 * ((m:ℝ) - r) * t - m * t^2 := by
          dsimp only [t]
          field_simp
          ring
        _ ≤ _ := by linarith only [mul_nonneg ht' (sub_nonneg.mpr hsr')]
    _ ≤ ∑ s ∈ u.powerset, a^s.card * b^(u \ s).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = (a + b)^u.card := by
      simpa using (Finset.prod_add (fun _ => a) (fun _ => b) u).symm
    _ ≤ 2^(2*m) := by
      rw [hu]
      exact pow_le_pow_left₀ (by positivity) (weight_sum t) _

/-- The degree-`r` monomials and all lower layers take up at most
`1/(8*(2*m+1))` of the Boolean cube under this explicit logarithmic gap. -/
theorem ball_small {m r : ℕ} (hm : 1 ≤ m) (hr : r ≤ m)
    (ht : (m:ℝ)*Real.log (8*(2*(m:ℝ)+1)) ≤ ((m:ℝ)-r)^2) :
    8*(2*m+1)*(((Finset.univ : Finset (Pair m)).powerset.filter
      (fun s => s.card ≤ r)).card) ≤ 2^(2*m) := by
  have hu : (univ : Finset (Pair m)).card = 2*m := by simp [Pair, two_mul]
  exact_mod_cast weighted_ball _ hu hm hr (by positivity) ht

end Ramsey.Local
