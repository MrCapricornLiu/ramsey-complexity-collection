module
public import Ramsey.CoreMix.Symmetric
public import Ramsey.CoreLocal.RowGoal
public import Ramsey.ReserveJanson.RatesGoal

/-! # An average repair changes a selected pair by the controlled cut error -/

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

def uniformLaw (k q : ℕ) : Fin k → Fin q → ℝ := fun _ _ => 1/(q:ℝ)

theorem uniform_prob (hq : 0 < q) (hr : 1/(q:ℝ) ≤ r) :
    Dist (fun _ : Fin q => 1/(q:ℝ)) r :=
  ⟨by simp [hq.ne'],fun _ => by positivity,fun _ => hr⟩

theorem avg_eq (g : Fin q → ℝ) :
    (∑ u, (1/(q:ℝ))*g u) = 𝔼 u, g u := by
  rw [← mul_sum,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  ring

theorem Repaired.allPairs (h : Repaired b R e M) (d : b.Valid k) (i j : Fin k) :
    Works b (weight (blocked R e i j) (M i j)) := by
  by_cases hij : i = j
  · subst j
    have hw : weight (blocked R e i i) (M i i) = (fun _ _ => 1) := by
      funext u v
      simp [weight,flag,h.diag,block_diag]
    rw [hw]; exact neutral d.cuts.1 d.cuts.2
  exact h.cuts i j hij

theorem average_error (h : Repaired b R e M) (d : b.Valid k)
    (hq : 0 < q) (hr : 1/(q:ℝ) ≤ b.short.atom) (i j : Fin k) :
    |(∑ u, ∑ v, 1/(q:ℝ)*(1/(q:ℝ))*template R e M i j u v)
      - 2 * bucketRates R e i j| ≤ b.init := by
  let p := fun _ : Fin q => 1/(q:ℝ)
  let Z := weight (blocked R e i j) (M i j)
  let f := fun _ : Fin q => (1:ℝ)
  have hp := uniform_prob hq hr
  have he := ((h.allPairs d i j _ d.short.1 d.ordered) p hp f (by simp [f])).2 p hp
  have hu : |∑ v, p v * deviation Z p f v| ≤ b.init := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans _ he
    exact sum_le_sum (fun v _ => by rw [abs_mul,abs_of_nonneg (hp.nonneg v)])
  have hv : bucketRates R e i j =
      ∑ u, ∑ v, p u * p v * flag (blocked R e i j u v) := by
    simp only [mul_assoc,p,bucketRates,expect_eq_sum_div_card,card_univ,
      Fintype.card_fin,div_eq_mul_inv,one_mul,mul_comm ((q:ℝ)⁻¹),← sum_mul]
  apply le_trans _ hu
  apply le_of_eq; congr 1
  rw [hv]
  unfold deviation
  simp only [mul_sum,← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold template f p Z weight
  ring

end Ramsey.CoreMix
