module
public import Ramsey.ReserveJanson.StabilityGoal
public import Ramsey.Mass.Random

/-! # Total numbers of off-diagonal pairs in each colour -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Ramsey.ReserveJanson

variable {V : Type} [Fintype V] [Nonempty V]

theorem dense_failure {ε : ℝ} (he : 0 < ε) (g : BitsGraph V) (c : Bool)
    (h : (1/2 + ε) * (Fintype.card V : ℝ)^2 <
      ∑ x : V × V, flag (x.1 ≠ x.2 ∧ edge g x.1 x.2 ≠ c)) :
    (𝔼 x, 𝔼 y, (2 * flag (x ≠ y ∧ edge g x y = c) - 1) * 1) < -(ε/4 * 1) := by
  rw [← expect_product', univ_product_univ, Fintype.expect_eq_sum_div_card,
    Fintype.card_prod, Nat.cast_mul, ← pow_two, div_lt_iff₀ (by positivity)]
  have hp (x : V × V) :
      (2 * flag (x.1 ≠ x.2 ∧ edge g x.1 x.2 = c) - 1) * 1 ≤
        1 - 2 * flag (x.1 ≠ x.2 ∧ edge g x.1 x.2 ≠ c) := by
    by_cases hx : x.1 = x.2
    · norm_num [flag,hx]
    by_cases hc : edge g x.1 x.2 = c <;> norm_num [flag,hx,hc]
  apply lt_of_le_of_lt (sum_le_sum (s := univ) (fun x _ => hp x))
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
    ← mul_sum]
  linarith only [h, show (0 : ℝ) < ε * (Fintype.card V : ℝ)^2 by positivity]

theorem balance_finite [LinearOrder V] {ε : ℝ} (he : 0 < ε)
    (hn : 8 ≤ ε * (Fintype.card V : ℝ)) :
    (𝔼 g : BitsGraph V, flag (¬ Balanced ε (edge g))) ≤
      2 * Real.exp (-(ε^2 * (Fintype.card V : ℝ)^2 / 512)) := by
  let P := fun (c : Bool) (g : BitsGraph V) =>
    (𝔼 x, 𝔼 y, (2 * flag (x ≠ y ∧ edge g x y = c) - 1) * 1) < -(ε/4 * 1)
  have h (g) (hg : ¬ Balanced ε (edge g)) : ∃ c, P c g := by
    unfold Balanced at hg
    push Not at hg
    obtain ⟨c,hc⟩ := hg
    exact ⟨c,dense_failure he g c hc⟩
  have hp (c) := Mass.weight_failure (V := V) c (fun _ _ => 1) (B := 1)
    (by norm_num) he hn (fun _ _ => by norm_num)
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    flag_union_bound (fun g : BitsGraph V => ¬ Balanced ε (edge g)) P h hp

theorem balance : BalanceGoal := by
  intro ε he η hη
  have hn := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  have hx : Tendsto (fun m : ℕ => ε^2 * ((2 : ℝ)^m)^2 / 512) atTop atTop := by
    simp only [sq]
    exact ((hn.atTop_mul_atTop₀ hn).const_mul_atTop (by positivity)).atTop_div_const
      (by norm_num)
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hx).eventually_le_const
    (show (0 : ℝ) < η / 2 by positivity)
  filter_upwards [(hn.const_mul_atTop he).eventually_ge_atTop 8, ht] with m hm hm'
  let _ := (Fintype.equivFin (Vert m)).linearOrder
  have hv : Fintype.card (Vert m) = 2^m := by simp [Vert]
  have hb := balance_finite (V := Vert m) he (by rw [hv]; push_cast; exact hm)
  rw [hv] at hb
  push_cast at hb
  apply hb.trans
  change Real.exp (-(ε^2 * ((2 : ℝ)^m)^2 / 512)) ≤ η / 2 at hm'
  exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hm'

end Ramsey.ReserveJanson
