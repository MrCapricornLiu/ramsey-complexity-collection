module
public import Ramsey.ReserveJanson.Bounds
public import Ramsey.ReserveJanson.Projection

/-! # Summing all position projections and obtaining an eligible mixture -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

private def initial (P r : ℝ) (j : ℕ) :=
  if j < 2 then 0 else if j = 2 then 24 / P ^ 2 else 3 * r ^ j

theorem cap_nonneg {r T : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ T) (s : ℕ) (P : ℝ) (j : ℕ) :
    0 ≤ cap s P r T j := by
  unfold cap
  split_ifs <;> positivity

private theorem initial_sum (k : ℕ) (P r : ℝ) (hr : 0 ≤ r) (h : (k : ℝ) * r ≤ 1 / 2) :
    (∑ j ∈ range (k + 1), (k.choose j : ℝ) * initial P r j) ≤
      (k : ℝ) ^ 2 * (24 / P ^ 2) + 6 * ((k : ℝ) * r) ^ 3 := by
  have ha (j) : 0 ≤ initial P r j := by unfold initial; split_ifs <;> positivity
  have ht : (∑ j ∈ range 3, (k : ℝ) ^ j * initial P r j) = (k : ℝ) ^ 2 * (24 / P ^ 2) := by
    simp [sum_range_succ, initial]
  calc
    _ ≤ ∑ j ∈ range (k + 1), (k : ℝ) ^ j * initial P r j :=
      sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow k j) (ha j)
    _ ≤ ∑ j ∈ range (3 + (k + 1)), (k : ℝ) ^ j * initial P r j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _))
        (fun j _ _ => mul_nonneg (by positivity) (ha j))
    _ ≤ _ := by
      rw [sum_range_add, ht]
      refine add_le_add (le_refl _) ?_
      calc
        _ ≤ ∑ j ∈ range (k + 1), 3 * ((k : ℝ) * r) ^ 3 * (1 / 2) ^ j := by
          refine sum_le_sum fun j _ => ?_
          rw [initial, ite_eq_right (by omega), ite_eq_right (by omega)]
          calc
            _ = 3 * ((k : ℝ) * r) ^ 3 * ((k : ℝ) * r) ^ j := by
              rw [pow_add, pow_add, mul_pow, mul_pow]
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h j) (by positivity)
        _ ≤ 3 * ((k : ℝ) * r) ^ 3 * 2 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
        _ = _ := by ring

theorem cap_sum (I : Type) [Fintype I] (s : ℕ) (P r T : ℝ)
    (hr : 0 ≤ r) (ht : 0 ≤ T) (h : (Fintype.card I : ℝ) * r ≤ 1 / 2) :
    (∑ U : Finset I, cap s P r T U.card) ≤ budget (Fintype.card I) P r T := by
  have hi (j) : cap s P r T j ≤ initial P r j + T := by
    unfold cap initial
    split
    · exact le_add_of_nonneg_right ht
    split
    · exact le_add_of_nonneg_right ht
    split
    · exact le_add_of_nonneg_right ht
    exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ ∑ U : Finset I, (initial P r U.card + T) := sum_le_sum fun U _ => hi _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, budget]
      refine add_le_add ?_ le_rfl
      rw [← powerset_univ, sum_powerset]
      simp only [sum_powersetCard, card_univ, nsmul_eq_mul]
      exact initial_sum _ P r hr h

theorem spread : SpreadGoal := by
  intro I X V J _ _ _ _ _ L F v K code G w Q s P r T ho hs hc hr
  exact ⟨fun _ he => hc.bound hs ho he, cap_sum I s P r T hc.ratio hc.tail hr⟩

theorem eligible : EligibleGoal := by
  intro I X V J B _ _ _ _ _ _ L F key v K code G w Q s P r T ho hd hs hc hr
  obtain ⟨hp,ht⟩ := spread I X V J L F v K code G w Q s P r T ho hs hc hr
  let M (U : Finset I) := cap s P r T U.card / 2 ^ edges F U
  have hM (U : Finset I) (he : 0 < edges F U) (x) :
      projection v (mix G w) U x ≤ M U :=
    (le_div_iff₀ (by positivity)).mpr (hp U he x)
  have heq := (shared I X V B F key v hd).2
  refine ⟨hs.mixed, le_trans (projection_bound X B I V (reserved F key v)
    v (mix G w) (edges F) M hs.mixed (fun x y => (heq x y).le) hM) (le_trans ?_ ht)⟩
  refine sum_le_sum fun U _ => ?_
  by_cases he : edges F U = 0
  · rw [cost, ite_eq_left he, mul_zero]
    exact cap_nonneg hc.ratio hc.tail s P _
  rw [cost, ite_eq_right he]
  exact (div_mul_cancel₀ _ (by positivity)).le

end Ramsey.ReserveJanson
