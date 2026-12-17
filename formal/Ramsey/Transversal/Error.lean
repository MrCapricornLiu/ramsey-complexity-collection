module
public import Ramsey.Transversal.StepGoal
public import Ramsey.Transversal.Pairs

/-! # A simultaneous error bound for every remaining position and pair -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

variable {I V : Type} [Fintype I] [Fintype V] {K : ℕ} {m κ δ ρ U : ℝ}
variable {D : I → I → V → V → Prop} {w : I → V → ℝ} {W R : I → V → V → ℝ}
  {S : Finset I} {p : V → ℝ} {i : I}

def raw (w : I → V → ℝ) (W : I → V → V → ℝ) (x : V) (j : I) :=
  updateRaw (w j) (W j) x

def joint (D : I → I → V → V → Prop) (w : I → V → ℝ)
    (W : I → V → V → ℝ) (x : V) (j l : I) :=
  |pair (D j l) (raw w W x j) (raw w W x l) - pair (D j l) (w j) (w l)|

def variation (D : I → I → V → V → Prop) (S : Finset I) (w : I → V → ℝ)
    (W : I → V → V → ℝ) (x : V) :=
  ∑ j ∈ S, (|drift (w j) (W j) (fun _ => 1) x| +
    |drift (w j) (W j) (fun y => smooth (Fintype.card V) (w j y)) x| +
    ∑ l ∈ S, joint D w W x j l)

omit [Fintype I] in
lemma Variation.pos (x : V) : 0 ≤ variation D S w W x := by
  unfold variation joint
  exact sum_nonneg fun _ _ => add_nonneg
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)

omit [Fintype I] in
lemma Variation.each {x : V} (h : variation D S w W x ≤ ρ) {j : I} (hj : j ∈ S) :
    |drift (w j) (W j) (fun _ => 1) x| ≤ ρ ∧
    |drift (w j) (W j) (fun y => smooth (Fintype.card V) (w j y)) x| ≤ ρ ∧
    ∀ l ∈ S, joint D w W x j l ≤ ρ := by
  have h0 (l : I) (_ : l ∈ S) : 0 ≤ joint D w W x j l := abs_nonneg _
  have ht : |drift (w j) (W j) (fun _ => 1) x| +
      |drift (w j) (W j) (fun y => smooth (Fintype.card V) (w j y)) x| +
      ∑ l ∈ S, joint D w W x j l ≤ ρ := by
    apply le_trans _ h
    unfold variation
    apply single_le_sum _ hj
    intro b _
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (sum_nonneg fun _ _ => abs_nonneg _)
  have h1 := (le_add_of_nonneg_right (sum_nonneg h0)).trans ht
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h1,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h1, fun _ hl =>
      (single_le_sum h0 hl).trans ((le_add_of_nonneg_left
        (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans ht)⟩

lemma sum_budget {u : I → ℝ} {c : ℝ} (hc : 0 ≤ c) (hu : ∀ j ∈ S, u j ≤ c) :
    ∑ j ∈ S, u j ≤ (Fintype.card I:ℝ)*c := by
  apply (sum_le_sum hu).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.card_le_univ) hc

lemma Variation.bound (C : Control (Fintype.card V) (Fintype.card I) K m κ δ ρ U)
    (hp : Dist K p) (hb : ∀ j ∈ S, within U (w j))
    (H : ∀ j ∈ S, Patch δ p (w j) (D i j) (W j) (R j)) :
    av p (fun x => flag (ρ < variation D S w W x)) ≤ 32*(Fintype.card I:ℝ)^2*δ/ρ := by
  have hd := C.prec
  have hk : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast C.positions
  refine av_bad hp Variation.pos C.tol ?_
  unfold variation
  rw [av_sum]
  apply (sum_budget (by positivity : 0 ≤ 2*1*δ + 2*2*δ + Fintype.card I*(12*δ)) ?_).trans
  · have hl := mul_le_mul_of_nonneg_left hk
      (show 0 ≤ (Fintype.card I:ℝ)*δ by positivity)
    nlinarith only [hl, mul_nonneg (sq_nonneg (Fintype.card I:ℝ)) hd.le]
  intro j hj
  rw [av_add,av_add,av_sum]
  refine add_le_add (add_le_add ((H j hj).cut 1 (by norm_num) _ (fun y => by simp))
    ((H j hj).cut 2 (by norm_num) _ (fun y => C.smooth_box (hb j hj y)))) ?_
  exact sum_budget (by positivity) fun l hl => (H j hj).pair_drift (H l hl) hp (D j l) hd.le

end Ramsey.Transversal
