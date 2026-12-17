module
public import Ramsey.CoreFlow.SetUp
public import Ramsey.CoreCost.Split

/-! # Bounds and stability for a sum of future predictions -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix
open Real (exp)

variable {I V : Type}
  {W B : Table I V} {k A η D θ τ L M H : ℝ} {x z : I → V} {p b : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I} {π : I → ℕ} {i j l : I}

variable [Fintype V]

variable {U : Finset I} {q : I → V → ℝ}

theorem predicted_nonneg (hW : Integral W B) (hq : ∀ l ∈ U, ∀ u, 0 ≤ q l u)
    (j : I) (v : V) : 0 ≤ forecast W B q U j v :=
  sum_nonneg fun l hl => sum_nonneg fun u _ =>
    mul_nonneg (hq l hl u) (hW.bounds _ _ _ _).2.2.1

theorem predicted_mono (hW : Integral W B) (h : ∀ l ∈ U, ∀ u, q l u ≤ A * p l u)
    (j : I) (v : V) : forecast W B q U j v ≤ A * forecast W B p U j v := by
  simp only [forecast,mul_sum,← mul_assoc]
  apply sum_le_sum
  intro l hl
  exact sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_right (h l hl u) (hW.bounds _ _ _ _).2.2.1

theorem predicted_le (hW : Integral W B) (hp : ∀ l ∈ U, Dist (p l) k)
    (j : I) (v : V) : forecast W B p U j v ≤ 2 * U.card := by
  apply le_trans (b:=∑ _ ∈ U, (2:ℝ))
  · apply sum_le_sum
    intro l hl
    apply le_trans (b:=∑ u, p l u * 2)
    · exact sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hW.bounds _ _ _ _).2.2.2 ((hp l hl).nonneg _)
    rw [← sum_mul,(hp l hl).mass,one_mul]
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem raw_nonneg (hW : Integral W B) (hp : ∀ l ∈ U, Dist (p l) k)
    (i : I) (y : V) : ∀ l ∈ U, ∀ u, 0 ≤ raw W p i y l u :=
  fun l hl u => mul_nonneg ((hp l hl).nonneg u) (hW.wt.lo _ _ _ _)

theorem raw_bound [Fintype I] (hW : Integral W B) (hp : ∀ l ∈ U, Dist (p l) k)
    (i : I) (y : V) (j : I) (v : V) :
    forecast W B (raw W p i y) U j v ≤ 4 * Fintype.card I := by
  have hd (l : I) (hl : l ∈ U) (u : V) : raw W p i y l u ≤ 2 * p l u := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hW.wt.hi _ _ _ _) ((hp l hl).nonneg _)
  exact (predicted_mono hW hd _ _).trans (by
    have hc : (U.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ U
    linarith only [predicted_le hW hp j v,hc])

omit [Fintype V] in
theorem before_spec (π : I → ℕ) (S : Finset I) (j : I) :
    before π S j ⊆ S := filter_subset _ _

omit [Fintype V] in
theorem before_first (hf : First S π i) (hj : j ∈ S.erase i) :
    before π S j = insert i (before π (S.erase i) j) := by
  ext l
  by_cases hl : l = i
  · subst l; simp [before,hf.key,hf.low _ hj]
  simp [before,hl]

theorem forecast_first (hf : First S π i) (hj : j ∈ S.erase i)
    (W B : Table I V) (p : I → V → ℝ) (v : V) :
    forecast W B p (before π S j) j v =
      (∑ y, p i y * mark W B i j y v) + forecast W B p (before π (S.erase i) j) j v := by
  rw [forecast,before_first hf hj,sum_insert (by simp [before])]
  rfl

end Ramsey.CoreFlow
