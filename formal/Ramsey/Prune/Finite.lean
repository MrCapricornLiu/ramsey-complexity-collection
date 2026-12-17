module
public import Ramsey.Prune.Law

/-! # Lower bounds for unshared semantic refutations on the original graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open BinaryRamsey Local
open Parity (K)

variable {m n d p t : ℕ}

theorem charge_enough (ht : 8 ≤ t) {l : ℕ}
    (h : 1/2 ≤ (l:ℝ)^2 * (1/2:ℝ)^(8*t^2)) : 2^(3*t^2) ≤ l := by
  rw [one_div (2:ℝ),inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at h
  have h₁ : (2:ℝ)^(8*t^2) ≤ 2*(l:ℝ)^2 := by linarith
  have h₂ : (2:ℝ)^((3*t^2)*2+1) ≤ (2:ℝ)^(8*t^2) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  rw [pow_succ,pow_mul] at h₂
  suffices (2:ℝ)^(3*t^2) ≤ l by exact_mod_cast this
  nlinarith [Nat.cast_nonneg (α:=ℝ) l]

theorem difficult (hw : WeightGoal) (ht : 8 ≤ t) (hr : 3*m ≤ 2^t) [NeZero n]
    (ω : Signed.Bits (3*m) n) {G : SimpleGraph (Vert m)} (a : Label m n)
    (hg : Good ω d t) (h : Model G ω a) : Difficult G d t := by
  obtain ⟨μ,hμ⟩ := hw _ _ t ht hr ω (hg _ (constant m n d))
  intro w A ha C l H hc
  have hn : LeafCost d μ (encode (relabel w a)) A ((1/2:ℝ)^(8*t^2)) :=
    leaves hμ h hg ha
  have hb := branch_cost hn (by positivity) H
  exact charge_enough ht (hμ.1.trans (lower_of_small hb hc))

theorem finite (hw : WeightGoal) (hprob : UniformGoal) : FiniteGoal := by
  intro m d n t p _ h
  obtain ⟨a⟩ := space h.space
  refine (transfer a (fun ω => Good ω d t) (fun G => Difficult G d t) ?_).trans
    (hprob (3*m) n t p h.scale _ (count h) bounded)
  intro g ω
  exact difficult hw h.scale.large h.scale.positions ω (labels a)

end Ramsey.Prune
