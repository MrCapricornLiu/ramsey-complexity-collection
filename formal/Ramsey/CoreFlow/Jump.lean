module
public import Ramsey.CoreFlow.Cap

/-! # Only a small set of values can make a capped sum grow too fast -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type} [Fintype V]
  {W B : Table I V} {k A η D : ℝ} {x z : I → V} {p : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I}

variable {m R t H : ℝ} {q : I → V → ℝ} {i j : I} {U : Finset I}

theorem count (hc : Cut (W j i) k η D) {r : V → ℝ} (hr : Dist r k) (hk : 0 ≤ k)
    (hp : Dist (p i) k) :
    ∃ s : Finset V, (∑ y ∈ s, p i y) ≤ D*k ∧
      ∀ y ∉ s, (∑ v, r v * W j i v y) ≤ 1+η := by
  let s := univ.filter fun y => η < |deviation (W j i) r (fun _ => 1) y|
  refine ⟨s,?_,?_⟩
  · apply (sum_le_sum fun y (_ : y ∈ s) => hp.atom y).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc r hr _ (fun _ => by norm_num)).1 hk
  intro y hy
  have hb : deviation (W j i) r (fun _ => 1) y ≤ η := by
    apply (le_abs_self _).trans
    by_contra! h
    exact hy (mem_filter.mpr ⟨mem_univ _,h⟩)
  simp only [deviation,mul_one,mul_sub,sum_sub_distrib,hr.mass] at hb
  linarith

theorem jump (hq : ∀ j v, 0 ≤ q j v) (hW : Matrix W)
    (hm : ∀ i j u v, W i j u v = 0 ∨ 1 ≤ W i j u v)
    (hi : i ∉ U) (hp : Dist (p i) k) (hk : 0 ≤ k) (hη : 0 ≤ η) (hd : 0 ≤ D)
    (hc : Cut (W j i) k η D)
    (hR : 0 < R) (ht : R ≤ H) (hx : norm q W m x U j ≤ H)
    (hsmall : ∀ v, 2*q j v*(2:ℝ)^m ≤ R*k) :
    ∃ s : Finset V, (∑ y ∈ s, p i y) ≤ D*k ∧ ∀ y ∉ s,
      norm q W m (Function.update x i y) (insert i U) j ≤ (1+η)*H := by
  by_cases h : norm q W m x U j * 2 ≤ R
  · refine ⟨∅,by rw [sum_empty]; positivity,fun y _ => ?_⟩
    exact (norm_double hq hW hm hi x y j m).trans (h.trans
      (ht.trans (le_mul_of_one_le_left (hR.le.trans ht) (by linarith))))
  let a := norm q W m x U j
  have ha : 0 < a := by dsimp [a]; linarith
  let r := fun v => capped q W m x U j v / a
  have hr : Dist r k := by
    constructor
    · unfold r; rw [← sum_div]; exact div_self ha.ne'
    · intro v; exact div_nonneg (cap_pos hq hW.lo _ _ _ _ _) ha.le
    intro v
    apply (div_le_iff₀ ha).mpr
    have hh := mul_le_mul_of_nonneg_right (le_of_not_ge h) hk
    unfold a
    linarith only [cap_le hq m W U j x v,hsmall v,hh]
  obtain ⟨s,hs,hb⟩ := count hc hr hk hp
  refine ⟨s,hs,?_⟩
  intro y hy
  apply (sum_le_sum fun v (_ : v ∈ univ) => cap_more hq hW hm hi x y j m v).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+η))
  have hh := hb y hy
  simp only [r,div_mul_eq_mul_div,← sum_div] at hh
  exact (div_le_iff₀ ha).mp hh

end Ramsey.CoreFlow
