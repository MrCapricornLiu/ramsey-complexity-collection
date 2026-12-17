module
public import Ramsey.ReserveJanson.BucketGoal

/-! # Uniform permutations send two different slots to a uniform ordered pair -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem perm_pair {a b u v : V} (hab : a ≠ b) (huv : u ≠ v) :
    ∃ σ : Equiv.Perm V, σ a = u ∧ σ b = v := by
  let τ := Equiv.swap a u
  have h : τ a = u := Equiv.swap_apply_left _ _
  have hu : u ≠ τ b := by rw [← h]; exact τ.injective.ne hab
  refine ⟨τ.trans (Equiv.swap (τ b) v), ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply, h, Equiv.swap_apply_of_ne_of_ne hu huv]

theorem perm_invariant {a b u v : V} (hab : a ≠ b) (huv : u ≠ v) (f : V → V → ℝ) :
    (𝔼 σ : Equiv.Perm V, f (σ u) (σ v)) = 𝔼 σ : Equiv.Perm V, f (σ a) (σ b) := by
  obtain ⟨τ, ha, hb⟩ := perm_pair hab huv
  apply Fintype.expect_equiv (Equiv.mulRight τ)
  intro σ
  change f (σ u) (σ v) = f (σ (τ a)) (σ (τ b))
  rw [ha, hb]

theorem sum_distinct_const (V : Type) [Fintype V] [DecidableEq V] (t : ℝ) :
    (∑ p : V × V, if p.1 ≠ p.2 then t else 0) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1) * t := by
  rw [Fintype.sum_prod_type]
  have h (u v : V) : (if u ≠ v then t else 0) = t - (if u = v then t else 0) := by
    by_cases huv : u = v <;> simp [huv]
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem perm_average {a b : V} (hab : a ≠ b) (f : V → V → ℝ) :
    (Fintype.card V : ℝ) * (Fintype.card V - 1) * (𝔼 σ : Equiv.Perm V, f (σ a) (σ b)) =
      ∑ p : V × V, if p.1 ≠ p.2 then f p.1 p.2 else 0 := by
  let f' := fun p : V × V => if p.1 ≠ p.2 then f p.1 p.2 else 0
  rw [← sum_distinct_const V]
  calc
    _ = ∑ p : V × V, 𝔼 σ : Equiv.Perm V, f' (σ p.1, σ p.2) := by
      apply sum_congr rfl
      rintro ⟨u,v⟩ _
      by_cases huv : u ≠ v
      · have h (σ : Equiv.Perm V) : σ u ≠ σ v := σ.injective.ne huv
        simp only [f', ite_eq_left huv, ite_eq_left (h _)]
        exact (perm_invariant hab huv f).symm
      · have he : u = v := not_not.mp huv
        simp [f', he]
    _ = _ := by
      rw [← expect_sum_comm]
      have h (σ : Equiv.Perm V) : (∑ p : V × V, f' (σ p.1, σ p.2)) = ∑ p : V × V, f' p :=
        Fintype.sum_equiv (σ.prodCongr σ) _ _ fun _ => rfl
      simp_rw [h]
      exact Fintype.expect_const _

end Ramsey.ReserveJanson
