module
public import Ramsey.CoreFlow.Stop
public import Ramsey.CoreFlow.Accept
public import Ramsey.CoreFlow.Loss

/-! # Constructing the partial sampler by induction -/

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

variable [Fintype I]
local notation "n" => Fintype.card I
local notation "J" => exp (θ+4*(n:ℝ)*tilt θ)

theorem drift_lo {ε : ℝ} (hθ : 0 ≤ θ) (he : 0 ≤ ε) (h : ℕ) : 0 ≤ drift h θ ε := by
  have := tilt_nonneg hθ
  unfold drift
  positivity

theorem construct (hW : Integral W B) (hc : CutAll W k η D) (he : 0 ≤ η+D*k)
    (hθ : 0 ≤ θ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) (hπ : Injective π)
    (x : I → V) (hs : Safe p b H L k S) (hh : 0 ≤ H)
    (hlim : H * (factor τ)^S.card * (2:ℝ)^L ≤ k) :
    ∃ w : (I → V) → ℝ,
      Flow W k (factor τ) S x p w ∧
      τ * (1 - ∑ z, w z) ≤ debt S.card (swell n θ τ) (drift n θ (η+D*k))
        (pot W B p b π S θ L) ∧
      ∀ z, w z ≠ 0 → stops B b π S L z := by
  induction S using Finset.strongInductionOn generalizing x p b H with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      refine ⟨point x,Flow.done _ _,?_,fun _ _ _ h => (notMem_empty _ h).elim⟩
      rw [sum_eq_single_of_mem x (mem_univ x)]
      · simp [debt,point,flag]
      exact fun z _ h => by simp [point,flag,h]
    obtain ⟨i,hf⟩ := first_of hπ.injOn h
    let s := clean W B p b S i L τ
    let q := fun y => trim L (raw W p i y) (addMark B b i y)
    have h0 := factor_ge ht
    have hH := mul_nonneg (zero_le_one.trans h0) hh
    have hsize : S.card = (S.erase i).card + 1 := (card_erase_add_one hf.key).symm
    have h₁ : factor τ * H * factor τ ^ (S.erase i).card * (2:ℝ)^L ≤ k := by
      rw [hsize,pow_succ] at hlim
      linarith only [hlim]
    have h₂ : factor τ * H * (2:ℝ)^L ≤ k :=
      le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hH (one_le_pow₀ h0)) (by positivity)) h₁
    have hh' (y : V) (hy : y ∈ s) :=
      ih _ (erase_ssubset hf.key) (Function.update x i y)
        (safe_step ht ht' hy hW hs hh h₂) hH h₁
    choose! g hg using hh'
    have tail : ∀ y ∈ s, Flow W k (factor τ) (S.erase i) (Function.update x i y) (q y) (g y) :=
      fun _ hy => (hg _ hy).1
    refine ⟨mix (p i) s g,Flow.step hf.key hs.prob s q g
      (fun _ hy _ hj => clean_bound ht ht' hy hW.wt hs hj) tail,?_,
      fun _ => stretch_mix hW hf hs tail (fun _ hy => (hg _ hy).2.2)⟩
    have hr := swell_ge hθ ht n
    have hd := drift_lo hθ he n
    rw [hsize]
    apply accumulate hr hd (pot_lo hs W B π θ) (hs.prob i hf.key)
      (cost_mean hW hc hs he hf hθ)
    · intro y hy
      exact (hg _ hy).2.1.trans (charge_ok hr hd (cost_lo hW hs i y θ π)
        (accepts hW hs ht ht' hy hθ π))
    intro y hy
    exact charge_bad hr hd (cost_lo hW hs i y θ π) (rejects hW hs hy hθ π)

end Ramsey.CoreFlow
