module
public import Ramsey.ReserveJanson.RatesGoal

/-! # Moving two distinguished slots by at most two transpositions -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} {q : ℕ}

def sampleMean (a b : Fin q → V) (f : V → V → ℝ) (σ : Equiv.Perm V) : ℝ :=
  𝔼 u, 𝔼 v, f (σ (a u)) (σ (b v))

theorem flag_ge_zero (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

theorem one_slot {a : Fin q → V} (ha : Injective a) (x : V) :
    (𝔼 u, flag (a u = x)) ≤ 1 / (q : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : ∃ u, a u = x
  · obtain ⟨u, rfl⟩ := h
    rw [Fintype.sum_eq_single u (fun v hv => by simp [flag, ha.ne hv])]
    simp [flag]
  push Not at h
  simp [flag, h]

variable [DecidableEq V]

theorem two_slots {a : Fin q → V} (ha : Injective a) (x y : V) :
    (𝔼 u, flag (Equiv.swap x y (a u) ≠ a u)) ≤ 2 / (q : ℝ) := by
  have h (u : Fin q) : flag (Equiv.swap x y (a u) ≠ a u) ≤
      flag (a u = x) + flag (a u = y) := by
    by_cases hx : a u = x
    · rw [show flag (a u = x) = 1 by simp [flag,hx]]
      apply le_trans _ (le_add_of_nonneg_right (flag_ge_zero _))
      unfold flag
      split <;> norm_num
    by_cases hy : a u = y
    · rw [show flag (a u = y) = 1 by simp [flag,hy]]
      apply le_trans _ (le_add_of_nonneg_left (flag_ge_zero _))
      unfold flag
      split <;> norm_num
    simp [flag,hx,hy, Equiv.swap_apply_of_ne_of_ne hx hy]
  apply (expect_le_expect (s := univ) (fun u _ => h u)).trans
  rw [expect_add_distrib, show (2 : ℝ) = 1 + 1 by norm_num, add_div]
  exact add_le_add (one_slot ha x) (one_slot ha y)

theorem moved {f : V → V → ℝ} (hf : ∀ x y, 0 ≤ f x y) (hf' : ∀ x y, f x y ≤ 1)
    (σ τ : Equiv.Perm V) (u v : V) :
    f (σ (τ u)) (σ (τ v)) ≤ f (σ u) (σ v) + flag (τ u ≠ u) + flag (τ v ≠ v) := by
  by_cases hu : τ u = u
  · by_cases hv : τ v = v
    · simp [hu,hv,flag]
    have he : flag (τ v ≠ v) = 1 := by simp [flag,hv]
    exact (hf' _ _).trans (he ▸ le_add_of_nonneg_left (add_nonneg (hf _ _) (flag_ge_zero _)))
  have he : flag (τ u ≠ u) = 1 := by simp [flag,hu]
  apply (hf' _ _).trans
  rw [he]
  exact (le_add_of_nonneg_left (hf _ _)).trans (le_add_of_nonneg_right (flag_ge_zero _))

theorem swap_mean {a b : Fin q → V} {f : V → V → ℝ} (hq : 0 < q)
    (ha : Injective a) (hb : Injective b) (hf : ∀ x y, 0 ≤ f x y) (hf' : ∀ x y, f x y ≤ 1)
    (σ : Equiv.Perm V) (x y : V) :
    sampleMean a b f (σ * Equiv.swap x y) ≤ sampleMean a b f σ + 4 / q := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have h := expect_le_expect (s := univ) (fun u _ => expect_le_expect (s := univ)
    (fun v _ => moved hf hf' σ (Equiv.swap x y) (a u) (b v)))
  simp only [expect_add_distrib, Fintype.expect_const] at h
  apply h.trans
  unfold sampleMean
  rw [show (4 : ℝ) = 2 + 2 by norm_num, add_div, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (two_slots ha x y)) (two_slots hb x y)

theorem force_pair {a b : Fin q → V} {f : V → V → ℝ} (hq : 0 < q)
    (ha : Injective a) (hb : Injective b) (hf : ∀ x y, 0 ≤ f x y) (hf' : ∀ x y, f x y ≤ 1)
    {x y u v : V} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ τ : Equiv.Perm V, τ x = u ∧ τ y = v ∧
      ∀ σ, sampleMean a b f (σ * τ) ≤ sampleMean a b f σ + 8 / q := by
  let α := Equiv.swap x u
  let β := Equiv.swap (α y) v
  have hx : α x = u := Equiv.swap_apply_left _ _
  have h : u ≠ α y := by rw [← hx]; exact α.injective.ne hxy
  refine ⟨β * α, ?_, Equiv.swap_apply_left _ _, ?_⟩
  · rw [Equiv.Perm.mul_apply, hx]
    exact Equiv.swap_apply_of_ne_of_ne h huv
  intro σ
  rw [← mul_assoc]
  apply (swap_mean hq ha hb hf hf' (σ * β) x u).trans
  have hβ : sampleMean a b f (σ * β) ≤ sampleMean a b f σ + 4 / q :=
    swap_mean hq ha hb hf hf' σ _ _
  rw [show (8 : ℝ) = 4 + 4 by norm_num, add_div, ← add_assoc]
  exact add_le_add hβ le_rfl

end Ramsey.ReserveJanson
