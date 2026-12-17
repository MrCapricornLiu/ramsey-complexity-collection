module
public import Ramsey.Transversal.Error

/-! # Initialization and persistence of the weight invariant -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

variable {I V : Type} [Fintype I] [Fintype V] {K : ℕ} {m κ η δ ρ U : ℝ}
variable {D : I → I → V → V → Prop} {w : I → V → ℝ} {W R : I → V → V → ℝ}
  {S : Finset I} {s : I → ℝ} {p : V → ℝ} {i : I}

lemma slack_le (S : Finset I) (hρ : 0 ≤ ρ) : slack S ρ ≤ Fintype.card I * ρ :=
  mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hρ

lemma slack_erase [DecidableEq I] (hi : i ∈ S) : slack (S.erase i) ρ = slack S ρ + ρ := by
  have hs := Finset.card_pos.mpr ⟨i,hi⟩
  rw [slack,slack,card_erase_of_mem hi,Nat.cast_sub hs,Nat.cast_one]
  ring

omit [Fintype I] in
lemma start_av (i : I) (f : V → ℝ) : av (startWeights I V i) f = 𝔼 x, f x := by
  rw [av,Fintype.expect_eq_sum_div_card]
  simp [startWeights,← mul_sum,div_eq_inv_mul]

omit [Fintype I] in
lemma start_pair (i j : I) (E : V → V → Prop) :
    pair E (startWeights I V i) (startWeights I V j) = density E := by
  simp only [pair,density,start_av]

lemma initial (C : Control (Fintype.card V) (Fintype.card I) K m κ δ ρ U) :
    Stable D m κ ρ U univ (startWeights I V) (fun _ => 0) := by
  have hn := C.n_pos
  have hm := C.m_pos
  have hw : (Fintype.card V:ℝ) * (1/(Fintype.card V:ℝ)) = 1 := by field_simp
  have he (i : I) : mass (startWeights I V i) = 1 := by
    simpa only [mass,startWeights,sum_const,card_univ,nsmul_eq_mul] using hw
  have hs : smooth (Fintype.card V) (1/(Fintype.card V:ℝ)) = 1/m := by
    rw [smooth,hw,show (1:ℝ)+1=2 by norm_num,← C.bits]
    have : 0 < log 2 := log_pos (by norm_num)
    field_simp
  constructor
  · exact fun _ _ _ => ⟨(one_div_pos.mpr hn).le, C.start⟩
  · intro i _
    simp [he,slack]
  · intro i _
    rw [entropy,he]
    simp only [slack,card_univ,sub_self,startWeights,hs]
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,hw]
    ring_nf; exact le_rfl
  · intro i _ j _ _
    simp [start_pair,slack]

def nextWeight (U : ℝ) (w : I → V → ℝ) (W : I → V → V → ℝ) (x : V) (j : I) :=
  clipped U (raw w W x j)

def payment (m : ℝ) (w : I → V → ℝ) (R : I → V → V → ℝ) (x : V) (j : I) :=
  stepCost m (w j) (R j) x

lemma Stable.persist [DecidableEq I] (A : Stable D m κ ρ U S w s)
    (C : Control (Fintype.card V) (Fintype.card I) K m κ δ ρ U) (hi : i ∈ S)
    (H : ∀ j ∈ S.erase i, Patch δ p (w j) (D i j) (W j) (R j)) {x : V}
    (hx : variation D (S.erase i) w W x ≤ ρ) :
    Stable D m κ ρ U (S.erase i) (nextWeight U w W x)
      (fun j => s j + payment m w R x j) := by
  constructor
  · exact fun j hj => C.clipped_within ((H j hj).raw_pos x)
  · intro j hj
    have hr := (abs_le.mp (Variation.each hx hj).1).2
    simp only [drift,av,mul_one] at hr
    have hb : mass (nextWeight U w W x j) ≤ mass (raw w W x j) :=
      sum_le_sum fun _ _ => min_le_right _ _
    apply hb.trans
    rw [slack_erase hi]
    have hu := A.upper j (mem_of_mem_erase hj)
    unfold mass raw at *
    linarith only [hu,hr]
  · intro j hj
    have hb := Variation.each hx hj
    apply ((H j hj).entropy_step C x hb.1 hb.2.1).trans
    rw [slack_erase hi,payment]
    linarith only [A.loss j (mem_of_mem_erase hj)]
  · intro j hj l hl h
    apply (pair_clip C.U_pos.le ((H j hj).raw_pos x) ((H l hl).raw_pos x) _).trans
    rw [slack_erase hi]
    have hr := (abs_le.mp ((Variation.each hx hj).2.2 l hl)).2
    have hr' := A.mixed j (mem_of_mem_erase hj) l (mem_of_mem_erase hl) h
    unfold raw at hr
    linarith only [hr,hr']

omit [Fintype I] in
lemma active_step [DecidableEq I] (sym : ∀ i j x y, D i j x y ↔ D j i y x)
    (hm : 0 < mass (w i)) (H : ∀ j ∈ S.erase i, Patch δ p (w j) (D i j) (W j) (R j))
    (x : V) (hx : 0 < normalize (w i) x) (y : I → V)
    (hy : Active D (S.erase i) (nextWeight U w W x) y) :
    Active D S w (Function.update y i x) := by
  have ha (j : I) (hj : j ∈ S) (hne : j ≠ i) : 0 < w j (y j) ∧ ¬D i j x (y j) :=
    (H j (mem_erase.mpr ⟨hne,hj⟩)).active
      ((hy.1 j (mem_erase.mpr ⟨hne,hj⟩)).trans_le (min_le_right _ _))
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact (div_pos_iff_of_pos_right hm).mp hx
    · rw [Function.update_of_ne h]
      exact (ha j hj h).1
  intro j hj l hl hjl
  by_cases h : j = i
  · subst j
    rw [Function.update_self,Function.update_of_ne hjl.symm]
    exact (ha l hl hjl.symm).2
  rw [Function.update_of_ne h]
  by_cases g : l = i
  · subst l
    rw [Function.update_self,sym]
    exact (ha j hj h).2
  rw [Function.update_of_ne g]
  exact hy.2 j (mem_erase.mpr ⟨h,hj⟩) l (mem_erase.mpr ⟨g,hl⟩) hjl

end Ramsey.Transversal
