module
public import Ramsey.ReserveJanson.Permutation

/-! # Symmetric bucket cost and the averaging argument -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {k q n : ℕ} {V : Type}

theorem sum_pricePair (f : Fin k → Fin k → ℝ) :
    (∑ i, ∑ j, if i < j then f i j else 0) =
      ∑ p : PricePair k, f p.1.1 p.1.2 := by
  rw [← Fintype.sum_prod_type' (fun i j => if i < j then f i j else 0)]
  have h : ∀ p : Fin k × Fin k, p ∈ univ.filter (fun p => p.1 < p.2) ↔ p.1 < p.2 :=
    fun _ => by simp
  rw [← sum_subtype _ h (fun p => f p.1 p.2), sum_filter]

theorem bucketCost_eq (R : Forbidden k V) (e : Fin k → Fin q → V) :
    bucketCost R e = ∑ p : PricePair k, 𝔼 u, 𝔼 v,
      flag (R p.1.1 p.1.2 (e p.1.1 u) (e p.1.2 v)) := by
  let W := fun i j => 𝔼 u, 𝔼 v, flag (R i j (e i u) (e j v))
  let B := fun i j => if i < j then W i j else 0
  have h (i j : Fin k) :
      (∑ u, ∑ v, 1 / (q : ℝ) * (1 / q) * flag (blocked R e i j u v)) =
        B i j + B j i := by
    have hc : (∑ u, ∑ v, 1 / (q : ℝ) * (1 / q) * flag (blocked R e i j u v)) =
        𝔼 u, 𝔼 v, flag (blocked R e i j u v) := by
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_div]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring
    rw [hc]
    rcases lt_trichotomy i j with hij|hij|hij
    · simp only [B, W, blocked, hij, not_lt_of_ge hij.le, true_and, false_and, or_false,
        ite_true, ite_false, add_zero]
    · subst j
      simp [B, blocked, flag]
    · simp only [B, W, blocked, hij, not_lt_of_ge hij.le, true_and, false_and, false_or,
        ite_true, ite_false, zero_add]
      exact expect_comm _ _ _
  change bucketCost R e = ∑ p : PricePair k, W p.1.1 p.1.2
  unfold bucketCost CorePartition.inputCost
  simp only [h, sum_add_distrib]
  rw [sum_comm (f := fun i j => B j i), ← sum_pricePair]
  change ((∑ i, ∑ j, B i j) + ∑ i, ∑ j, B i j) / 2 = ∑ i, ∑ j, B i j
  ring

variable [Fintype V] [DecidableEq V]

theorem bucket_average (R : Forbidden k V) (hv : Fintype.card V = n) (hq : 0 < q)
    (hn : 2 ≤ n) (e : Fin k × Fin q ↪ V) :
    (𝔼 σ : Equiv.Perm V, bucketCost R (fun i u => σ (e (i,u)))) =
      volume R / ((n : ℝ) * (n - 1)) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) * (n - 1) ≠ 0 := by positivity
  rw [volume, sum_div]
  simp only [bucketCost_eq, expect_sum_comm]
  apply sum_congr rfl
  intro p _
  rw [expect_comm]
  let t := (∑ x : V × V, flag (x.1 ≠ x.2 ∧ R p.1.1 p.1.2 x.1 x.2)) /
    ((n : ℝ) * (n - 1))
  have h (u v : Fin q) :
      (𝔼 σ : Equiv.Perm V, flag (R p.1.1 p.1.2 (σ (e (p.1.1,u))) (σ (e (p.1.2,v))))) = t := by
    have he : e (p.1.1,u) ≠ e (p.1.2,v) :=
      e.injective.ne fun h => p.2.ne (Prod.mk.inj h).1
    have ha := perm_average he (fun a b => flag (R p.1.1 p.1.2 a b))
    rw [hv] at ha
    apply (eq_div_iff hn0).mpr
    rw [mul_comm, ha]
    apply sum_congr rfl
    intro x _
    by_cases hx : x.1 ≠ x.2 <;> simp [hx, flag]
  have hu (u : Fin q) :
      (𝔼 σ : Equiv.Perm V, 𝔼 v, flag (R p.1.1 p.1.2 (σ (e (p.1.1,u))) (σ (e (p.1.2,v))))) = t := by
    rw [expect_comm]
    simp_rw [h]
    exact Fintype.expect_const _
  simp_rw [hu]
  exact Fintype.expect_const _

theorem bucket : BucketGoal := by
  intro k q n V _ _ R hv hq hn hk
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k × Fin q) ≤ Fintype.card V by simpa [hv] using hk)
  obtain ⟨σ, _, hσ⟩ := exists_le_of_expect_le univ_nonempty (bucket_average R hv hq hn e).le
  exact ⟨fun i u => σ (e (i,u)), σ.injective.comp e.injective, hσ⟩

end Ramsey.ReserveJanson
