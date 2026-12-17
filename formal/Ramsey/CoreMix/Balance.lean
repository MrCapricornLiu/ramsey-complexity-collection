module
public import Ramsey.CoreMix.Average
public import Ramsey.CoreMix.Mask

/-! # Total and row costs of the repaired template -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Forbidden Opposite blocked bucketCost)
variable {n k q : ℕ} {a : ℝ} {V : Type} {G : BitsGraph V} {c : Bool}
  {R : Forbidden k V} {e : Fin k → Fin q → V} {b : Budget}
  {X : Type} [Fintype X] {W : X → X → ℝ}
  {i j : Fin k} {u v : Fin q} {r : ℝ}

variable {M : Forbidden k (Fin q)}

open ReserveJanson (bucketRates)

theorem all_rows (h : Repaired b R e M) (d : b.Valid k)
    (hq : 0 < q) (hr : 1/(q:ℝ) ≤ b.short.atom) (i : Fin k) :
    |avgDegree (uniformLaw k q) (template R e M) i -
      2 * load (bucketRates R e) univ i| ≤ k * b.init := by
  simp only [avgDegree,degree,load,uniformLaw,mul_sum,← mul_assoc]
  rw [sum_comm (s:=univ (α:=Fin q)) (t:=univ (α:=Fin k)),← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun j _ => average_error h d hq hr i j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem row_cost (A : Table (Fin k) (Fin q)) (p : Fin k → Fin q → ℝ) :
    ∑ i, avgDegree p A i = 2 * inputCost p A := by
  simp only [avgDegree,degree,inputCost,mul_sum,← mul_assoc]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  ring

theorem rate_cost (R : Forbidden k V) (e : Fin k → Fin q → V) :
    (∑ i, 2 * load (bucketRates R e) univ i) = 4 * bucketCost R e := by
  have he (i j : Fin k) :
      (∑ u, ∑ v, 1/(q:ℝ)*(1/(q:ℝ))*flag (blocked R e i j u v)) = bucketRates R e i j := by
    simp only [mul_assoc,bucketRates,expect_eq_sum_div_card,card_univ,
      Fintype.card_fin,div_eq_mul_inv,one_mul,mul_comm ((q:ℝ)⁻¹),← sum_mul]
  simp only [bucketCost,inputCost,he,load]
  rw [← mul_sum]
  ring

theorem total_bound (h : Repaired b R e M) (d : b.Valid k)
    (hq : 0 < q) (hr : 1/(q:ℝ) ≤ b.short.atom) :
    inputCost (uniformLaw k q) (template R e M) ≤
      2 * bucketCost R e + (k:ℝ)^2 * b.init / 2 := by
  have hd := sum_le_sum (s:=univ) fun i _ => (le_abs_self _).trans (all_rows h d hq hr i)
  rw [sum_sub_distrib,row_cost,rate_cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hd
  linarith only [hd]

theorem balance : BalanceGoal := by
  intro n k q a V G c R e b hq hr d hc he hG hR
  obtain ⟨M,h⟩ := repair hc he hG hR
  exact ⟨_,h.masked d,total_bound h d hq hr⟩

end Ramsey.CoreMix
