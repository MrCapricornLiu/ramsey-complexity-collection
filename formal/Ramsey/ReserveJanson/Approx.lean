module
public import Ramsey.ReserveJanson.Rates
public import Ramsey.ReserveJanson.Variance

/-! # Sampling all position densities at once -/

@[expose] public section
noncomputable section
open Finset Function Filter
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem mean_abs {X : Type} [Fintype X] [Nonempty X] {a : ℝ} (ha : 0 < a) (f : X → ℝ)
    (h : (𝔼 x, f x ^ 2) ≤ a^2) : (𝔼 x, |f x|) ≤ a := by
  have h₀ (x) : 2 * a * |f x| ≤ f x ^ 2 + a ^ 2 := by
    linarith only [sq_nonneg (|f x| - a), sq_abs (f x)]
  have hh := expect_le_expect (s := univ) (fun x _ => h₀ x)
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 2 * a by positivity)
  linarith only [h, hh]

variable {V : Type} [Fintype V] [DecidableEq V] {q k : ℕ}

theorem sample_global (R : Forbidden k V) (i j : Fin k)
    {a b : Fin q → V} (hq : 0 < q) (hd : ∀ u v, a u ≠ b v) :
    (𝔼 σ, sampleMean a b (fun u v => flag (chosen R i j u v)) σ) = globalRates R i j := by
  let u : Fin q := ⟨0,hq⟩
  have hn : (1 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (Nontrivial.mk ⟨_, _, hd u u⟩)
  rw [sample_expect hq hd _ (hd u u), globalRates, eq_div_iff (by positivity),
    mul_comm, perm_average (hd u u) (fun u v => flag (chosen R i j u v))]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.1 ≠ p.2 <;> simp [flag,hp]

theorem pair_error (R : Forbidden k V) (e : Fin k × Fin q ↪ V) (i j : Fin k)
    {a : ℝ} (hq : 0 < q) (ha : 0 < a) (hqa : 8 / (q : ℝ) ≤ a ^ 2) :
    (𝔼 σ : Equiv.Perm V, |globalRates R i j - bucketRates R (fun i u => σ (e (i,u))) i j|) ≤ a := by
  by_cases hij : i = j
  · subst j
    simp only [(global_kernel R).diag, (bucket_kernel R _).diag, sub_self, abs_zero,
      Fintype.expect_const]
    exact ha.le
  let x := fun i u => e (i,u)
  let f := fun u v => flag (chosen R i j u v)
  have hi (i) : Injective (x i) := fun u v huv => (Prod.mk.inj (e.injective huv)).2
  have hd (u v) : x i u ≠ x j v := fun h => hij (Prod.mk.inj (e.injective h)).1
  have h₂ := variance (x i) (x j) f hq (hi i) (hi j) hd
    (fun _ _ => flag_ge_zero _) (fun _ _ => by unfold f flag; split <;> norm_num)
  let B := sampleMean (x i) (x j) f
  have he : (𝔼 σ, B σ) = globalRates R i j := sample_global R i j hq hd
  have h := mean_abs ha (fun σ => B σ - (𝔼 τ, B τ)) (h₂.trans hqa)
  rw [he] at h
  simpa only [abs_sub_comm (globalRates R i j), B, sampleMean, f, x, chosen, bucketRates, blocked] using h

theorem approx : ApproxGoal := by
  intro k q V _ _ a R hq hk ha hqa
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k × Fin q) ≤ Fintype.card V by simpa using hk)
  let β := fun σ : Equiv.Perm V => fun i u => σ (e (i,u))
  have h : (𝔼 σ, ∑ i, ∑ j, |globalRates R i j - bucketRates R (β σ) i j|) ≤
      a * (k : ℝ)^2 := by
    simp only [expect_sum_comm]
    apply le_trans (b := ∑ _ : Fin k, ∑ _ : Fin k, a) (sum_le_sum fun i _ =>
      sum_le_sum fun j _ => pair_error R e i j hq ha hqa)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨σ,_,hσ⟩ := exists_le_of_expect_le univ_nonempty h
  exact ⟨β σ, σ.injective.comp e.injective, hσ⟩

theorem rates_limit : RatesLimitGoal := by
  intro ε he
  let a := ε / 9
  have ha : 0 < a := by unfold a; positivity
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (show (1 : ℝ) < 2 by norm_num)).eventually_le_const (show (0 : ℝ) < a^2 / 48 by positivity)
  filter_upwards [h] with m hm
  intro V _ _ q R hv hq hq'
  have hq0 : 0 < q := by
    by_contra! hz
    have hzero : q = 0 := by omega
    rw [hzero, mul_zero] at hq'
    exact (by positivity : 0 < 2^m).not_ge hq'
  have h₀ : (2 : ℝ)^m ≤ 6 * m * q := by exact_mod_cast hq'
  have h₁ : 8 / (q : ℝ) ≤ a^2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [pow_one, div_le_div_iff₀ (by positivity) (by positivity)] at hm
    apply le_of_mul_le_mul_left _ (show 0 < 6 * (m : ℝ) from
      pos_of_mul_pos_left ((show (0 : ℝ) < 2^m by positivity).trans_le h₀) (by positivity))
    linarith only [hm, mul_le_mul_of_nonneg_left h₀ (sq_nonneg a)]
  obtain ⟨e, hi, hb⟩ := approx (q := q) R hq0 (by rwa [hv]) ha h₁
  refine ⟨e,hi,hb.trans ?_⟩
  unfold a
  push_cast
  exact le_of_eq (by ring)

end Ramsey.ReserveJanson
