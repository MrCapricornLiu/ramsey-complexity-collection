module
public import Ramsey.ReserveJanson.RatesGoal
public import Ramsey.ReserveJanson.Bucket

/-! # Symmetric position kernels and their masses -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} {k q : ℕ}

theorem upper_mass {D : Fin k → Fin k → ℝ} (h : CoreCost.Kernel D) :
    CoreCost.mass D univ = ∑ p : PricePair k, D p.1.1 p.1.2 := by
  let W := fun i j => if i < j then D i j else 0
  have hw (i j) : D i j = W i j + W j i := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [W, hij, not_lt_of_ge hij.le]
    · simp [W, h.diag]
    · simp [W, hij, not_lt_of_ge hij.le, h.symm i j]
  unfold CoreCost.mass
  rw [← sum_pricePair]
  change _ = ∑ i, ∑ j, W i j
  simp only [hw, sum_add_distrib]
  rw [sum_comm (f := fun i j => W j i)]
  ring

theorem bucket_kernel (R : Forbidden k V) (e : Fin k → Fin q → V) :
    CoreCost.Kernel (bucketRates R e) := by
  constructor
  · intro i
    simp [bucketRates, blocked, flag]
  · intro i j
    unfold bucketRates
    rw [expect_comm]
    simp only [blocked, or_comm]
  · intro i j
    apply expect_nonneg
    intro u _
    apply expect_nonneg
    intro v _
    unfold flag
    split <;> norm_num

theorem global_kernel [Fintype V] (R : Forbidden k V) :
    CoreCost.Kernel (globalRates R) := by
  constructor
  · intro i
    simp [globalRates, chosen, flag]
  · intro i j
    unfold globalRates
    congr 1
    apply Fintype.sum_equiv (Equiv.prodComm V V)
    rintro ⟨u,v⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, chosen, ne_comm, or_comm]
  · intro i j
    unfold globalRates
    have h : 0 ≤ (Fintype.card V : ℝ) * (Fintype.card V - 1) := by
      rcases Nat.eq_zero_or_pos (Fintype.card V) with he|he
      · simp [he]
      · have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast he
        positivity
    apply div_nonneg _ h
    apply sum_nonneg
    intro x _
    unfold flag
    split <;> norm_num

theorem rates : RatesGoal := by
  intro k q V _ R e
  refine ⟨bucket_kernel R e, global_kernel R, ?_, ?_⟩
  · rw [upper_mass (bucket_kernel R e), bucketCost_eq]
    apply sum_congr rfl
    intro p _
    simp [bucketRates, blocked, p.property, not_lt_of_ge p.property.le]
  · rw [upper_mass (global_kernel R), volume, sum_div]
    apply sum_congr rfl
    intro p _
    simp [globalRates, chosen, p.property, not_lt_of_ge p.property.le]

end Ramsey.ReserveJanson
