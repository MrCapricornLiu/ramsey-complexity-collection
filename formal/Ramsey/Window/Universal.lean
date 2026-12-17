module
public import Ramsey.Window.Estimates
public import Ramsey.Window.Orbits
public import Ramsey.Window.Color
public import Ramsey.Window.Growth
public import Ramsey.Window.Light

/-! # Local certificates, trees and products in every labeling on one graph event -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open Channel (Ready)
open BinaryRamsey
open Local (Rich)
variable {m : ℕ} {e κ : ℝ}

theorem dist_bound (hm : 1 ≤ m) (hd : bits m + 2 ≤ m) :
    2^m + 2 * dist m ≤ 2^(2*m-rateDeg m) := by
  have hpow : 2*2^(m-1) = 2^m := by
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel hm]
  have hlog : m+1 ≤ 2^(bits m + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [show 2*m-rateDeg m = m+(bits m + 1)+1 by unfold rateDeg; omega,pow_succ,pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog))
  unfold dist
  rw [Nat.mul_add 2,hpow]
  exact le_of_eq (by ring)

theorem enough (hd : bits m + 2 ≤ m) :
    2*2^m ≤ 2^(2*m-rateDeg m) := by
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold rateDeg; omega)

theorem ready (hm : 1 ≤ m) (h : Estimates m e κ) :
    Ready (S m (rateDeg m)) e κ (cutoff (2*m)) (scale m) := by
  have hs : (Fintype.card (Ix m) : ℝ) ≤ 2^(2*m) := by exact_mod_cast (ix_bounds m).2
  have hr : rateDeg m ≤ m := Nat.sub_le ..
  refine ⟨moves _ _,many _ _ h.orbits,h.room _ _ (ix_bounds m).1 (rank_bound _ _),
    growth_cut (enough h.degree) (GrowthProof.grows_at (card_pair m) (by omega)),
    ?_,?_,h.bias_pos,h.bias_le,h.exponent,h.margin,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (by norm_num)) (Real.exp_pos _).le) h.small
  · exact le_trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (add_le_add_left hs _)) (by norm_num)) h.large
  · unfold cutoff
    positivity
  · unfold scale
    positivity

theorem code_bound (hm : 528 ≤ m) (h : Estimates m e κ) :
    (𝔼 x, flag (Channel.block (S m (rateDeg m)) x = true)) ≤ (1/2:ℝ)^(m*2^m+m+1) := by
  have hp : 1 ≤ m := by omega
  have hi : Nonempty (Ix m) := by
    apply Fintype.card_pos_iff.mp
    have h₂ : 2^m < 2^(2*m) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := (ix_bounds m).1
    omega
  obtain ⟨i⟩ := hi
  have hc : (light (S m (rateDeg m)) (W m)).ncard ≤ cap m :=
    (light_le _).trans (LightProof.sparse_at hm (card_pair m) (Nat.sub_le ..))
  have ht : 2*cap m ≤ 2^(tests m) := by rw [tests,cap,pow_succ,mul_comm]
  exact (Channel.conclusion i (ready hp h) (min_weight (dist_bound hp h.degree)) hc ht).trans h.tail

theorem rich_bound (hm : 528 ≤ m) (h : Estimates m e κ) :
    (𝔼 g : RG m, flag (¬Rich g (rateDeg m))) ≤ (1/2:ℝ)^(m*2^m+m) := by
  have ht := enough h.degree
  have h₀ : 0 < 2^m := by positivity
  refine (missing (by omega)).trans ((mul_le_mul_of_nonneg_left (code_bound hm h)
    (by norm_num)).trans ?_)
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem universal_at (hm : 528 ≤ m) (h : Estimates m e κ) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬Uniform G)) ≤ 2 * (1/2:ℝ)^m := by
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (card_vert m)
  have h₂ := all_names (rich_bound hm h)
  rw [← expect_simple] at h₂ ⊢
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro g _
  by_cases hbad : RamseyBad (Positions m) g
  · change RamseyBad (Fin (3*m)) g at hbad
    unfold flag
    rw [ite_eq_left hbad]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad (Fin (3*m)) g) = 0 by exact ite_eq_right hbad,zero_add]
  apply flag_mono
  intro hb
  by_contra hn
  apply hb
  intro u
  have hu := unsat_of_not_bad u g hbad
  refine ⟨hu,fun f he => ?_⟩
  have hr : Rich f (rateDeg m) := by
    by_contra h
    exact hn ⟨u,f,he,h⟩
  have hp : Pieces f (m+(bits m+2)) := hr.pieces (by unfold rateDeg; omega)
  exact ⟨hr.noLocal,hp,hp.short_tree (by omega) (by omega) (he.symm ▸ hu)⟩

end Ramsey.Window
