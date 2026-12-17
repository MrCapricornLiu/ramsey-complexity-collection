module
public import Ramsey.CorePartition.SelectionGoal
public import Ramsey.CorePartition.Residual

/-! # One Bernoulli variable per unordered pair of groups -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I G : Type} [Fintype G]

def key (a b : G) : G × G :=
  if Fintype.equivFin G a < Fintype.equivFin G b then (a,b) else (b,a)

theorem key_symm (a b : G) : key a b = key b a := by
  by_cases h : a = b
  · subst b
    rfl
  rcases lt_or_gt_of_ne ((Fintype.equivFin G).injective.ne h) with h|h
  · simp only [key,ite_eq_left h,ite_eq_right h.not_gt]
  simp only [key,ite_eq_left h,ite_eq_right h.not_gt]

theorem key_ne {a b c d : G} (hac : a ≠ c) (had : a ≠ d) : key a b ≠ key c d := by
  unfold key
  split_ifs <;> simp [hac,had]

theorem edge_distinct {a b c d : G} (hd : Distinct4 a b c d) :
    Distinct4 (key a b) (key b c) (key c d) (key d a) := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  refine ⟨key_ne hab hac,key_ne hac had,?_,key_ne hbc hbd,key_ne hbd hab.symm,
    key_ne hcd hac.symm⟩
  rw [key_symm a b]
  exact key_ne hbd hab.symm

def coin (R : G → G → ℝ) (e : G × G) (b : Bool) : ℝ :=
  if b then defer (R e.1 e.2) else 1 - defer (R e.1 e.2)

omit [Fintype G] in
theorem coin_law {R : G → G → ℝ} (hR : Block R) : ProductLaw (coin R) := by
  refine ⟨fun e => ?_,fun e b => ?_⟩
  · rw [Fintype.sum_bool]
    simp [coin]
  obtain ⟨hl,hu,_⟩ := balance _ (hR.lo e.1 e.2) (hR.hi e.1 e.2)
  cases b
  · exact sub_nonneg.mpr (by linarith)
  exact hl

abbrev Toss (G : Type) := G × G → Bool

def drawn (z : Toss G) (a b : G) : Prop := a ≠ b ∧ z (key a b) = true

theorem drawn_diag (z : Toss G) (a : G) : ¬ drawn z a a := fun h => h.1 rfl

theorem drawn_symm (z : Toss G) (a b : G) : drawn z a b ↔ drawn z b a := by
  rw [drawn,drawn,key_symm a b,ne_comm]

theorem reserved_eval (g : I → G) (z : Toss G) {i j : I} (h : g i ≠ g j) :
    reserved g (drawn z) i j = flag (z (key (g i) (g j)) = true) := by
  rw [reserved,drawn,and_iff_right h]

omit [Fintype G] in
theorem reserved_nonneg (g : I → G) (E : G → G → Prop) (i j : I) : 0 ≤ reserved g E i j := by
  unfold reserved flag
  split_ifs <;> norm_num

theorem reserved_kernel (g : I → G) (z : Toss G) : Kernel (reserved g (drawn z)) := by
  refine ⟨fun i => ?_,fun i j => ?_,reserved_nonneg g (drawn z)⟩
  · simp [reserved,flag,drawn_diag]
  rw [reserved,reserved,drawn_symm z (g i) (g j)]

omit [Fintype G] in
theorem reserved_bound (g : I → G) (E : G → G → Prop) (i j : I) : reserved g E i j ≤ 1 := by
  unfold reserved flag
  split_ifs <;> norm_num

variable {R : G → G → ℝ} {D : I → I → ℝ} {g : I → G}

theorem key_value (hR : Block R) {a b : G} :
    R (key a b).1 (key a b).2 = R a b := by
  unfold key
  split_ifs
  · rfl
  exact hR.symm _ _

theorem coin_mean (hR : Block R)
    (hd : ∀ i j, g i ≠ g j → R (g i) (g j) = D i j)
    {i j : I} (h : g i ≠ g j) (f : ℝ → ℝ) :
    (∑ b, coin R (key (g i) (g j)) b * f (flag (b = true))) =
      defer (D i j) * f 1 + (1 - defer (D i j)) * f 0 := by
  rw [Fintype.sum_bool]
  simp [coin,flag,key_value hR,hd i j h]

end Ramsey.CorePartition
