module
public import Ramsey.Prune.Goal

/-! # Signed bounds survive restriction by any number of low-degree equations -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open Local
open Parity (K Func V)
open Guards (mark)

def ch (z : K) : ℝ := if z = 0 then 1 else -1

theorem abs_ch (z : K) : |ch z| = 1 := by unfold ch; split <;> norm_num

theorem ch_add (x y : K) : ch (x+y) = ch x * ch y := by
  have all : ∀ a : K, a = 0 ∨ a = 1 := by decide
  rcases all x with rfl|rfl <;> rcases all y with rfl|rfl <;> norm_num [ch]
  decide

variable {X σ : Type} [Fintype X]
  {d : ℕ} {μ : X → ℝ} {u : X → Bits σ} {S T : Set X} {a b : ℝ}

def integral (μ : X → ℝ) (u : X → Bits σ) (S : Set X) (f : Func σ) :=
  𝔼 x, μ x * (ch (f (u x)) * Guards.mark (x ∈ S))

def Small (d : ℕ) (μ : X → ℝ) (u : X → Bits σ) (S : Set X) (a : ℝ) :=
  ∀ f ∈ V σ d, |integral μ u S f| ≤ a

def carrier (u : X → Bits σ) (C : Line σ K) := {x | falsifies C (u x)}

theorem Small.more (h : Small d μ u S a) (hab : a ≤ b) : Small d μ u S b :=
  fun f hf => (h f hf).trans hab

theorem Small.test (h : Small d μ u S a) {q : Func σ} (hq : q ∈ V σ d) :
    Small d μ u {x ∈ S | q (u x) ≠ 0} a := by
  intro f hf
  have he : 2 * integral μ u {x ∈ S | q (u x) ≠ 0} f =
      integral μ u S f - integral μ u S (f+q) := by
    rw [integral,integral,integral,mul_expect,← expect_sub_distrib]
    apply expect_congr rfl
    intro x _
    rw [Set.mem_ofPred_eq,Pi.add_apply,ch_add,Guards.mark_and]
    by_cases hh : q (u x) = 0
    · simp [ch,Guards.mark,hh]
    simp [ch,Guards.mark,hh]
    split_ifs <;> ring
  have h₁ := abs_le.mp (h f hf)
  have h₂ := abs_le.mp (h (f+q) (Submodule.add_mem _ hf hq))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Small.cut (h : Small d μ u S a) {C : Line σ K} (hc : Bound d C) :
    Small d μ u (S ∩ carrier u C) a := by
  induction C using Finset.induction_on with
  | empty =>
    have he : S ∩ carrier u ∅ = S := by ext; simp [carrier,falsifies]
    rwa [he]
  | @insert P C hp ih =>
    have hi := ih fun Q hQ => hc Q (mem_insert_of_mem hQ)
    have he : S ∩ carrier u (insert P C) = {x ∈ S ∩ carrier u C | booleanEval P (u x) ≠ 0} := by
      ext x
      simp only [carrier,Set.mem_inter_iff,Set.mem_ofPred_eq,falsifies,forall_mem_insert]
      tauto
    rw [he]
    exact hi.test (booleanEval_mem_rm _ (hc P (mem_insert_self _ _)))

theorem Small.shrink (h : Small d μ u S a) {C : Line σ K} (hc : Bound d C)
    (hsub : carrier u C ⊆ S) :
    Small d μ u (carrier u C) a := by
  simpa only [Set.inter_eq_self_of_subset_right hsub] using h.cut hc

end Ramsey.Prune
