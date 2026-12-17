module
public import Ramsey.CoreFlow.Jump
public import Ramsey.CoreFlow.Exceptions

/-! # Simultaneous bounds on normalizing constants for any list of tests -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V]
  {W B : Table I V} {k A η D : ℝ} {x z : I → V} {p : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I}

variable {q : I → V → ℝ} {U : Finset I} {j : I} {m R : ℝ}

omit [Fintype I] in
theorem norm_growth (hq : ∀ j v, 0 ≤ q j v) (hW : Matrix W)
    (hm : ∀ i j u v, W i j u v = 0 ∨ 1 ≤ W i j u v)
    (hk : 0 ≤ k) (hη : 0 ≤ η) (hd : 0 ≤ D) (hc : CutAll W k η D)
    (hR : 0 < R) (hsmall : ∀ j v, 2*q j v*(2:ℝ)^m ≤ R*k) (hj : j ∉ U) :
    BoundedGrowth (fun S x => norm q W m x (U \ S) j) R k η (D*k) := by
  intro T x i hi p hp H ht hx
  dsimp only at hx ⊢
  have hit : i ∉ U \ T := by simp [hi]
  by_cases hu : i ∈ U
  · obtain ⟨s,hs,h⟩ := jump (p:=fun _ => p) hq hW hm hit hp hk hη hd
      (hc j i (by rintro rfl; contradiction)) hR ht hx (hsmall j)
    rw [sdiff_erase hu]
    refine ⟨s,hs,h,fun y => (norm_double hq hW hm hit _ y j m).trans ?_⟩
    linarith only [hx]
  have he : U \ T.erase i = U \ T := by
    ext l
    by_cases hl : l = i
    · subst l; simp [hu]
    simp [hl]
  refine ⟨∅,by rw [sum_empty]; positivity,?_,?_⟩
  · intro y _
    rw [he,norm_same _ _ _ _ hit]
    exact hx.trans (le_mul_of_one_le_left (hR.le.trans ht) (by linarith))
  intro y
  rw [he,norm_same _ _ _ _ hit]
  linarith only [hx,hR,ht]

theorem union_event {J : Type} (hw : ∀ z, 0 ≤ w z)
    (s : Finset J) (E : J → (I → V) → Prop) (r : ℝ)
    (h : ∀ i ∈ s, event w (E i) ≤ r) :
    event w (fun x => ∃ i ∈ s, E i x) ≤ s.card * r := by
  have h' : (∑ i ∈ s, event w (E i)) ≤ s.card * r :=
    (sum_le_sum h).trans (by rw [sum_const,nsmul_eq_mul])
  apply le_trans _ h'
  unfold event
  rw [sum_comm (s:=s)]
  apply sum_le_sum
  intro z _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw _)
  have h0 (i : J) (_ : i ∈ s) : 0 ≤ flag (E i z) := by unfold flag; split <;> norm_num
  rw [flag]
  split
  · rename_i he
    obtain ⟨i,hi,hz⟩ := he
    apply le_trans _ (single_le_sum h0 hi)
    simp [flag,hz]
  exact sum_nonneg h0

theorem tail : TailGoal := by
  intro I V _ _ W k A η D hW hm hk hη hd hc x p w hw m R r hR hp hsmall L hL
  apply union_event hw.nonneg L
    (fun a z => ¬Normal p W m (R*(1+η)^Fintype.card I*2^r) z a.2 a.1)
  intro a ha
  have h := norm_growth (fun j => (hp j).nonneg) hW hm hk hη hd hc
    (zero_lt_one.trans_le hR) hsmall (hL a ha)
  have hx : norm p W m x (a.2 \ univ) a.1 ≤ R := by
    rw [sdiff_eq_empty_iff_subset.mpr (subset_univ _)]
    exact (norm_zero hp _ _ _ _).trans hR
  have hh := growth (zero_le_one.trans hR) hη (by positivity) h hw r R _ le_rfl hx le_rfl
  simp only [sdiff_empty,card_univ] at hh
  simp only [CoreCost.Normal,not_le]
  apply le_trans hh
  rw [risk,mul_pow (Fintype.card I:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow (Fintype.card I) (r+1))
    (by positivity)

end Ramsey.CoreFlow
