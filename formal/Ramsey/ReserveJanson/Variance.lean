module
public import Ramsey.ReserveJanson.Swap
public import Ramsey.ReserveJanson.Permutation

/-! # A second moment bound without counting four-tuples -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} {a b : Fin q → V} {f : V → V → ℝ}

theorem sample_expect (hq : 0 < q) (hd : ∀ u v, a u ≠ b v) (f : V → V → ℝ)
    {x y : V} (hxy : x ≠ y) :
    (𝔼 σ, sampleMean a b f σ) = 𝔼 σ : Equiv.Perm V, f (σ x) (σ y) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  unfold sampleMean
  rw [expect_comm]
  have h (u : Fin q) :
      (𝔼 σ : Equiv.Perm V, 𝔼 v, f (σ (a u)) (σ (b v))) =
        𝔼 σ : Equiv.Perm V, f (σ x) (σ y) := by
    rw [expect_comm]
    simp_rw [fun v => perm_invariant hxy (hd u v) f]
    exact Fintype.expect_const _
  simp_rw [h]
  exact Fintype.expect_const _

theorem mixed_moment (hq : 0 < q) (ha : Injective a) (hb : Injective b)
    (hd : ∀ u v, a u ≠ b v) (hf : ∀ x y, 0 ≤ f x y) (hf' : ∀ x y, f x y ≤ 1)
    {x y : V} (hxy : x ≠ y) :
    (𝔼 σ : Equiv.Perm V, f (σ x) (σ y) * sampleMean a b f σ) ≤
      (𝔼 σ, sampleMean a b f σ)^2 + 8 / q := by
  let B := sampleMean a b f
  let μ := 𝔼 σ, B σ
  let t : ℝ := 8 / q
  let H := fun (ρ σ : Equiv.Perm V) => f (σ (ρ x)) (σ (ρ y)) * B σ
  have hρ (ρ : Equiv.Perm V) :
      (𝔼 σ : Equiv.Perm V, f (σ x) (σ y) * B σ) ≤ 𝔼 σ, (H ρ σ + t) := by
    obtain ⟨τ, hx, hy, ht⟩ := force_pair hq ha hb hf hf' hxy (ρ.injective.ne hxy)
    have he : (𝔼 σ : Equiv.Perm V, f (σ (τ x)) (σ (τ y)) * B (σ * τ)) =
        𝔼 σ : Equiv.Perm V, f (σ x) (σ y) * B σ :=
      Fintype.expect_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
    rw [← he, hx, hy]
    apply expect_le_expect
    intro σ _
    apply (mul_le_mul_of_nonneg_left (ht σ) (hf _ _)).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (hf' _ _))
  have hσ (σ : Equiv.Perm V) : (𝔼 ρ, H ρ σ) = μ * B σ := by
    unfold H
    rw [← expect_mul]
    have h : (𝔼 ρ : Equiv.Perm V, f (σ (ρ x)) (σ (ρ y))) =
        𝔼 ρ : Equiv.Perm V, f (ρ x) (ρ y) :=
      Fintype.expect_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
    rw [h, ← sample_expect hq hd f hxy]
  have h := expect_le_expect (s := univ) (fun ρ _ => hρ ρ)
  rw [Fintype.expect_const, expect_comm] at h
  simp only [expect_add_distrib, Fintype.expect_const, hσ, ← mul_expect] at h
  rw [sq]
  exact h

theorem variance : VarianceGoal := by
  intro V _ _ q a b f hq ha hb hd hf hf'
  let _ : NeZero q := ⟨hq.ne'⟩
  let B := sampleMean a b f
  let μ := 𝔼 σ, B σ
  have h₂ : (𝔼 σ, B σ ^ 2) ≤ μ^2 + 8 / q := by
    have h (σ) : B σ ^ 2 = 𝔼 u, 𝔼 v, f (σ (a u)) (σ (b v)) * B σ := by
      rw [sq]
      simp only [← expect_mul]
      rfl
    simp_rw [h]
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro u _
    rw [expect_comm]
    exact expect_le univ_nonempty fun v _ => mixed_moment hq ha hb hd hf hf' (hd u v)
  change (𝔼 σ, (B σ - μ)^2) ≤ 8 / q
  have h (σ) : (B σ - μ)^2 = B σ ^ 2 - B σ * (2*μ) + μ^2 := by ring
  simp only [h, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← expect_mul]
  change (𝔼 σ, B σ ^ 2) - μ * (2*μ) + μ^2 ≤ 8 / q
  linarith only [h₂]

end Ramsey.ReserveJanson
