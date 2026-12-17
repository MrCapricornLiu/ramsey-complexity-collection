module
public import Ramsey.Mass.Cost

@[expose] public section

/-! # Budgets attached to the remaining positions -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

variable {I V : Type} [Fintype I] [Fintype V] {D : I → I → V → V → Prop}
    {B K δ : ℝ} {A : Table D δ} {S : Finset I} {i j : I} {w : I → V → ℝ}

def total (A : Table D δ) (w : I → V → ℝ) : ℝ :=
  ∑ i, ∑ j, offset (w i) (A i j)

theorem total_nn (A : Table D δ) (w : I → V → ℝ) : 0 ≤ total A w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => offset_nn _ _

theorem total_row (A : Table D δ) (w : I → V → ℝ) (i : I) (S : Finset I) :
    (∑ j ∈ S, offset (w i) (A i j)) ≤ total A w := by
  refine le_trans (sum_le_univ_sum_of_nonneg fun _ => offset_nn (w i) (A i _)) ?_
  exact single_le_sum (f:=fun l => ∑ j, offset (w l) (A l j))
    (fun _ _ => sum_nonneg fun _ _ => offset_nn _ _) (mem_univ i)

def next (A : Table D δ) (B : ℝ) (S : Finset I) (w : I → V → ℝ)
    (i : I) (x : V) (j : I) : V → ℝ :=
  if j ∈ S then step B (w j) (A i j) x else w j

theorem av_total [Nonempty V] (a : Draw (w i)) (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ j, Box (w j) B) (A : Table D δ) (S : Finset I) :
    av a (fun x => total A (next A B S w i x)) ≤
      total A w + (Fintype.card I:ℝ)^2 * (2*B^2*δ) := by
  have h (j l : I) :
      av a (fun x => offset (next A B S w i x j) (A j l)) ≤ offset (w j) (A j l) + 2*B^2*δ := by
    by_cases hj : j ∈ S
    · simp only [next,ite_eq_left hj]
      exact av_offset a hB (hw i) (hw j) _ _
    · simp only [next,ite_eq_right hj,av_const]
      exact le_add_of_nonneg_right (by positivity)
  simp only [total,av_sum]
  refine le_trans (sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun l _ => h j l) ?_
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

namespace Plan

variable (P : Plan A K)

def Valid (P : Plan A K) (B : ℝ) (w : I → V → ℝ) : Prop :=
  (∀ j, Box (w j) B) ∧ ∀ j y, w j y ≠ 0 → P.live j y

theorem valid_next (hB : 0 ≤ B) (hw : P.Valid B w) (S : Finset I)
    (i : I) (x : V) : P.Valid B (next A B S w i x) := by
  constructor
  · intro j
    unfold next
    split
    · exact step_box hB (hw.1 j) _ _
    · exact hw.1 j
  intro j y h
  apply hw.2
  intro he
  apply h
  unfold next
  split <;> simp [step,he,min_eq_right hB]

def fund (S : Finset I) (j : I) (y : V) : ℝ :=
  if P.live j y then
    Real.exp (4 * ∑ i ∈ S, if P.before i j then rate A i j y else 0)
  else 1

theorem positive (i j : I) (y : V) :
    0 ≤ if P.before i j then rate A i j y else 0 := by
  split
  · exact expect_nonneg fun x _ => (A i j).lo x y
  · exact le_rfl

theorem range (hK : 1 ≤ K) (S : Finset I) (j : I) (y : V) :
    1 ≤ P.fund S j y ∧ P.fund S j y ≤ K := by
  unfold fund
  split
  next h =>
    exact ⟨Real.one_le_exp (mul_nonneg (by norm_num) (sum_nonneg fun i _ => P.positive i j y)),
      le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sum_le_univ_sum_of_nonneg fun i => P.positive i j y) (by norm_num : (0:ℝ) ≤ 4)))
        (P.limit j y h)⟩
  next => exact ⟨le_rfl,hK⟩

theorem pays (hi : i ∈ S) (he : P.before i j) (y : V) (hy : P.live j y) :
    P.fund (S.erase i) j y * (1+4*rate A i j y) ≤ P.fund S j y := by
  simp only [fund,ite_eq_left hy]
  conv_rhs =>
    rw [← sum_erase_add _ _ hi,ite_eq_left he,mul_add,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by rw [add_comm]; exact Real.add_one_le_exp _)
    (Real.exp_pos _).le

end Plan
end Ramsey.Mass
