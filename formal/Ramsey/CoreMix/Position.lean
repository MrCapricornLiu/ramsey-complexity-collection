module
public import Ramsey.CoreMix.Closed
public import Ramsey.CoreLocal.Rows
public import Ramsey.CorePartition.Localization
public import Ramsey.ReserveJanson.Rates

/-! # Recovering the loads of the original position pairs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Index Token Tuple Forbidden bucketSize bucketRates bucketCost Opposite Covers)
variable {m L M : ℕ} {d a ε : ℝ} {f : Front} {V : Type}
local notation "q" => bucketSize m
local notation "slots" => (3*m)
variable {graph : BitsGraph V}
  {R : Forbidden (3*m) V} {e : Fin (3*m) → Fin (bucketSize m) → V}
  {A : Table (Fin (3*m)) (Fin (bucketSize m))} {c : Bool}
  {p : Fin (3*m) → Fin (bucketSize m) → ℝ}

theorem deviation_transfer {I X : Type} [Fintype I] [Fintype X] {p : I → X → ℝ}
    {A : Table I X} {w : I → ℝ} {e : ℝ} (hp : ProductLaw p)
    (h : ∀ i, |avgDegree p A i - w i| ≤ e) :
    inputDeviation p A w ≤ rowSpread p A + (Fintype.card I:ℝ)*e := by
  apply le_trans (b := ∑ i, ((∑ u, p i u * |degree p A i u - avgDegree p A i|) + e))
  · apply sum_le_sum
    intro i _
    have he : (∑ u, p i u * e) = e := by rw [← sum_mul,hp.mass,one_mul]
    conv_rhs => rhs; rw [← he]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro u _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub_le _ (avgDegree p A i) _).trans (add_le_add_right (h i) _)) (hp.nonneg i u)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  exact le_rfl

theorem close_row (cl : Closed m L M d a f graph R e A) (hd : 0 < d) (hd' : 5*d ≤ 1/4)
    (hcost : inputCost (uniformLaw slots q) A ≤ (2+5*d)*(m:ℝ)^2)
    (havg : ∀ i, |avgDegree (uniformLaw slots q) A i - 2 * load (bucketRates R e) univ i| ≤
      (slots:ℕ)*f.b.init) :
    inputDeviation (uniformLaw slots q) A (fun i => 2*load (bucketRates R e) univ i)
      ≤ (9 * Real.sqrt (5*d) + d)*(m:ℝ)^2 := by
  apply le_trans (deviation_transfer cl.setup.law havg)
  have he := rowStability cl.setup.law cl.mask.template (by positivity) hd' hcost
    (fun _ hp hu => cl.floor hp hu)
  rw [Fintype.card_fin]
  linarith only [he,cl.setup.less]

theorem near (cl : Closed m L M d a f graph R e A) (hd : 0 < d) (hd' : 5*d ≤ 1/4)
    (hcost : inputCost (uniformLaw slots q) A ≤ (2+5*d)*(m:ℝ)^2)
    (havg : ∀ i, |avgDegree (uniformLaw slots q) A i - 2 * load (bucketRates R e) univ i| ≤
      (slots:ℕ)*f.b.init)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    {α : ℝ} (hα : α ≤ ε^2/1024) (h₁ : 2*d ≤ α) (h₂ : 9 * Real.sqrt (5*d) + 2*d ≤ α) :
    ∃ U : Finset (Fin slots), |(U.card:ℝ) - 2*m| ≤ ε*m ∧
      mass (bucketRates R e) univ - mass (bucketRates R e) U ≤ ε*(m:ℝ)^2 := by
  obtain ⟨D,hD,hb,hs,hf⟩ := cl.matrix cl.setup.law uniform_mild
    (fun i => 2*load (bucketRates R e) univ i)
  have hm : 0 < (m:ℝ) := by exact_mod_cast cl.setup.positive.1
  apply localization hD (ReserveJanson.bucket_kernel R e) hm hε hε' (by linarith) hα
  · linarith only [hb,hcost,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (m:ℝ)),
      mul_nonneg hd.le (sq_nonneg (m:ℝ))]
  · linarith only [hs,close_row cl hd hd' hcost havg,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (m:ℝ))]
  intro h
  apply hf
  intro U
  rw [cl.setup.threshold]
  exact (h U).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hd,h₁]) hm.le) (by positivity))

end Ramsey.CoreMix
