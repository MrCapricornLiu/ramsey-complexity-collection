module
public import Ramsey.Transversal.Propagation

/-! # Uniform margins and integer rounding -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Layer

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d R : ℕ}
  {c ε δ t σ a A : ℝ}

open Filter

structure Margin (a c ε : ℝ) : Prop where
  pos : 0 < a
  kind : a ≤ 1/2 ∨ a = 1
  step : 0 < ε
  small : ε ≤ 1/4
  room : 2*threshold a + 5*ε ≤ 2*c

lemma margin (ha : 0 < a) (hb : a ≤ 1/2 ∨ a = 1) (hc : threshold a < c) :
    ∃ ε, Margin a c ε := by
  refine ⟨min (1/4) ((c - threshold a)/4),ha,hb,lt_min (by norm_num) (by linarith),min_le_left _ _,?_⟩
  linarith [min_le_right (1/4:ℝ) ((c - threshold a)/4)]

structure Big (ε : ℝ) (n : ℕ) : Prop where
  hn : 0 < n
  fine : 1 ≤ ε * (n:ℝ)
  many : 1 ≤ bits n
  enough : 1 ≤ ε * bits n

lemma big (he : 0 < ε) (A : ℝ) : ∀ᶠ n : ℕ in atTop, Big ε n ∧ A+1 ≤ bits n := by
  have hb : Tendsto bits atTop atTop := by
    change Tendsto (fun n : ℕ => log (n:ℝ) / log 2) atTop atTop
    simp only [div_eq_mul_inv]
    exact Tendsto.atTop_mul_const (by positivity)
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/ε)),
    hb.eventually (eventually_ge_atTop 1),hb.eventually (eventually_ge_atTop (1/ε)),
    hb.eventually (eventually_ge_atTop (A+1))] with n hn hnum hm hbits ha
  exact ⟨⟨hn,(div_le_iff₀' he).mp hnum,hm,(div_le_iff₀' he).mp hbits⟩,ha⟩

lemma factor (hs : 0 < σ) : ∃ R : ℕ, 8 ≤ σ*R :=
  ⟨⌈8/σ⌉₊,(div_le_iff₀' hs).mp (Nat.le_ceil _)⟩

lemma names [Nonempty V] (hb : Big ε (Fintype.card V)) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ C : Finset V, t ≤ share C ∧ share C ≤ t+ε := by
  let n := Fintype.card V
  have hn : (0:ℝ) < n := by unfold n; positivity
  have hc : ⌈t*n⌉₊ ≤ #(univ : Finset V) := by
    rw [card_univ,Nat.ceil_le]
    exact mul_le_of_le_one_left hn.le hu
  obtain ⟨C,_,_,hs⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hc
  refine ⟨C,?_,?_⟩
  · rw [share,hs,le_div_iff₀ hn]
    exact Nat.le_ceil _
  rw [share,hs,div_le_iff₀ hn,add_mul]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ t*n)).le.trans
    (add_le_add le_rfl hb.fine)

namespace Margin

variable (M : Margin a c ε)
include M

lemma le : a ≤ 1 := by rcases M.kind with h|h <;> linarith

lemma budget : 0 ≤ 2*c - ε := by
  have h : 0 ≤ threshold a := by
    have h₁ := lt_min M.pos (by norm_num : (0:ℝ) < 1/2)
    have h₂ : 0 < 1-min a (1/2) := by linarith [min_le_right a (1/2:ℝ)]
    unfold threshold
    positivity
  linarith [M.room,M.step]

lemma parabola (_hδ : 0 ≤ δ) (hδ' : δ ≤ a) :
    δ*(1-δ) ≤ 2*threshold a := by
  unfold threshold
  rcases M.kind with h|h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hδ')
      (show 0 ≤ 1-a-δ by linarith only [h,hδ'])]
  · rw [h,min_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)]
    nlinarith only [sq_nonneg (δ - 1/2)]

lemma degree {n : ℕ} (h : Big ε n) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ d : ℕ, (t+ε)*bits n ≤ d ∧ (d:ℝ) ≤ 2*bits n ∧ (d:ℝ) ≤ (t+2*ε)*bits n := by
  have hp := h.many
  have he := M.step
  have hb : 0 < bits n := by linarith
  have hd : (⌈(t+ε)*bits n⌉₊:ℝ) ≤ (t+2*ε)*bits n :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [h.enough])
  refine ⟨_,Nat.le_ceil _,hd.trans ?_,hd⟩
  exact mul_le_mul_of_nonneg_right (by linarith [M.small]) hb.le

lemma cost [Nonempty V] {B C : Finset V} {t m : ℝ} (hm : 0 ≤ m)
    (hd : (d:ℝ) ≤ (t+2*ε)*m)
    (hx : t * (share C * (1-share B)) ≤ 2*threshold a + 2*ε) :
    d * (share C * (1-share B)) ≤ (2*c-ε) * m := by
  have hB := share_range B
  have hC := share_range C
  have hr := mul_nonneg hC.1 (sub_nonneg.mpr hB.2)
  have hs := (mul_le_of_le_one_right hC.1 (sub_le_self 1 hB.1)).trans hC.2
  apply (mul_le_mul_of_nonneg_right hd hr).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hm
  linarith only [mul_le_mul_of_nonneg_left hs M.step.le,hx,M.room]

end Margin

end Layer
end Ramsey.Transversal
