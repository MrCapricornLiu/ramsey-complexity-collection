module
public import Ramsey.Matching.ColumnTail

/-! # Uniform matching estimate for all bounded weights -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {s n κ : ℕ}

theorem panel_average (P : Panel n → Prop) (j : Fin s) :
    (𝔼 R : MatchBits s n, mark (P (R j))) = 𝔼 T, mark (P T) := by
  rw [avg_update j (fun R : MatchBits s n => mark (P (R j)))]
  simp only [update_self, Fintype.expect_const]

theorem trigger_tail [NeZero n] (a : Scale s n (unitScale n)) (d : Address s n (unitScale n)) :
    (𝔼 R, mark (Trigger d R)) ≤ tiny (unitScale n) ((unitScale n)^800 * n) := by
  unfold Trigger
  dsimp only
  by_cases hS : 0 < dens (region d.1 d.2.1)
  · simp only [hS, true_and]
    rw [panel_average]
    exact frequent_tail a hS d.2.2
  · simp only [hS, false_and, mark_not not_false, Fintype.expect_const]
    exact (a.tiny_pos _).le

theorem union_cost (a : Scale s n κ) :
    (Fintype.card (Address s n κ) : ℝ) * tiny κ (κ^800 * n) ≤ tiny κ (κ^600 * n) := by
  have hc : (Fintype.card (Address s n κ) : ℝ) ≤ (κ:ℝ)^(κ^500 * n) := by
    exact_mod_cast address_card a
  refine a.spend hc ?_
  have h₁ := Nat.mul_le_mul_right n (Nat.pow_le_pow_right a.kpos (by decide : 500 ≤ 600))
  have h₂ := Nat.mul_le_mul_right n (double_pow a (by decide : 600 < 800))
  rw [Nat.mul_assoc] at h₂
  omega


theorem scale_target (a : Scale s n κ) :
    tiny κ (κ^600 * n) ≤ 1 / (n:ℝ)^(4*s) := by
  have he (m : ℕ) (hm : 3 ≤ m) : 8192*4 ≤ κ^m :=
    (show 8192*4 ≤ 64^3 by decide).trans
      ((Nat.pow_le_pow_left a.large 3).trans (Nat.pow_le_pow_right a.kpos hm))
  unfold tiny
  apply one_div_le_one_div_of_le (pow_pos a.n0 _)
  refine (pow_le_pow_left₀ a.n0.le a.nhi (4*s)).trans ?_
  rw [← pow_mul, ← Nat.mul_assoc]
  exact pow_le_pow_right₀ a.k1 (Nat.mul_le_mul (he 600 (by decide)) (a.r_le.trans a.k_n))

theorem matching_bound (a : Scale s n (unitScale n)) :
    (𝔼 R : MatchBits s n, mark (¬ Matched R)) ≤ 1 / (n:ℝ)^(4*s) := by
  have : NeZero n := ⟨a.npos.ne'⟩
  exact (mark_union _ Trigger (fun _ => triggered a) (trigger_tail a)).trans
    ((union_cost a).trans (scale_target a))

/-- Uniform in both full-side weights and every off-diagonal table. -/
theorem result : Ramsey.Signed.MatchGoal := by
  filter_upwards [eventually_scale 64] with n hn
  intro s hs hs'
  exact matching_bound (scale_of hn hs hs')

end Ramsey.Matching
