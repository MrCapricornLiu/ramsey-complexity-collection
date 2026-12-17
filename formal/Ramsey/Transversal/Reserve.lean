module
public import Ramsey.Transversal.ReserveGoal

/-! # Exponential reserve for the remaining positions

Each row pays in advance for all remaining positions of at least its
own priority. Removing a maximal position releases that charge in
every retained row, covering the exponential moment of its increment.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal
namespace ReserveProof

variable {I V : Type} [Fintype I] [Fintype V]
  {b : I → I → ℝ} {n K : ℕ} {κ η m δ ρ U : ℝ}

private def cost (P : Plan b κ η) (m δ ρ : ℝ) (j i : I) : ℝ :=
  if P.priority j ≤ P.priority i then
    b j i/P.F i + surcharge (Fintype.card I) m κ δ ρ else 0

private def row (P : Plan b κ η) (m δ ρ : ℝ) (S : Finset I) (s : I → ℝ) (j : I) : ℝ :=
  exp (κ*m/128 * (s j - (1 - P.F j - κ/4) + (1+κ/16) * ∑ i ∈ S, cost P m δ ρ j i))

private theorem extra (C : Control n (Fintype.card I) K m κ δ ρ U) :
    0 ≤ surcharge (Fintype.card I) m κ δ ρ := by
  have := C.m_pos
  have := C.pos
  have := C.prec
  have := C.tol
  unfold surcharge
  positivity

/-- The total surcharge and the inflation factor together consume
at most κ/8 of the initial slack in each row. -/
private theorem initial (C : Control n (Fintype.card I) K m κ δ ρ U)
    (P : Plan b κ η) (j : I) :
    row P m δ ρ univ (fun _ => 0) j ≤ exp (-(κ^2*m/1024)) := by
  have h : (∑ i, cost P m δ ρ j i) ≤ 1 - P.F j - κ/2 + κ/32 := by
    calc
      _ ≤ ∑ i, ((if P.priority j ≤ P.priority i then b j i/P.F i else 0) +
          surcharge (Fintype.card I) m κ δ ρ) := by
        refine sum_le_sum fun i _ => ?_
        unfold cost
        split
        · exact le_rfl
        · simpa using extra C
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        exact add_le_add (P.incoming j) C.bonus
  have hk := C.pos
  have hm := C.m_pos
  have h₁ : (∑ i, cost P m δ ρ j i) ≤ 1 := by linarith only [h, hk, P.lo j]
  have h₂ : -(1 - P.F j - κ/4) + (1+κ/16) * (∑ i, cost P m δ ρ j i) ≤ -κ/8 := by
    linarith only [h, hk, mul_le_mul_of_nonneg_left h₁ hk.le]
  unfold row
  rw [exp_le_exp, zero_sub]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ κ*m/128)).trans_eq (by ring)

private theorem safe (C : Control n (Fintype.card I) K m κ δ ρ U)
    (hb : ∀ i j, 0 ≤ b i j) (P : Plan b κ η) {S : Finset I} {s : I → ℝ}
    (h : reserve P m δ ρ S s < 1) (j : I) (hj : j ∈ S) : s j ≤ 1 - P.F j - κ/4 := by
  have hk := C.pos
  have hm := C.m_pos
  have hrow : row P m δ ρ S s j < 1 :=
    (single_le_sum (f := row P m δ ρ S s) (fun _ _ => (exp_pos _).le) hj).trans_lt h
  have hcost (i : I) : 0 ≤ cost P m δ ρ j i := by
    unfold cost
    split
    · exact add_nonneg (div_nonneg (hb _ _) (hk.le.trans (P.lo i))) (extra C)
    · exact le_rfl
  unfold row at hrow
  rw [exp_lt_one_iff] at hrow
  have hmul : 0 ≤ (1+κ/16) * (∑ i ∈ S, cost P m δ ρ j i) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => hcost i)
  by_contra! hbad
  exact hrow.not_ge (mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr hbad.le) hmul))

/-- For a retained row, replace the term for the chosen position
by its random increment. Ties also pay for this replacement. -/
private theorem step [DecidableEq I] (C : Control n (Fintype.card I) K m κ δ ρ U)
    (P : Plan b κ η) {S : Finset I} (s : I → ℝ) {i j : I}
    {p : V → ℝ} {Y : V → I → ℝ}
    (hi : i ∈ S) (hji : P.priority j ≤ P.priority i) (hp : Dist K p)
    (hy : ∀ x, 0 ≤ Y x j ∧ Y x j ≤ 4/m)
    (hd : av p (fun x => Y x j) ≤ b j i/P.F i + surcharge (Fintype.card I) m κ δ ρ) :
    av p (fun x => row P m δ ρ (S.erase i) (fun t => s t + Y x t) j) ≤
      row P m δ ρ S s j := by
  let t := κ*m/128
  let A := s j - (1 - P.F j - κ/4) + (1+κ/16) * ∑ l ∈ S.erase i, cost P m δ ρ j l
  have h := av_exp hp C.m_pos C.pos C.le hy hd
  have he : cost P m δ ρ j i = b j i/P.F i + surcharge (Fintype.card I) m κ δ ρ :=
    ite_eq_left hji
  calc
    _ = exp (t*A) * av p (fun x => exp (t * Y x j)) := by
      rw [← av_mul]
      apply av_congr
      intro x
      rw [← exp_add]
      unfold row t A
      congr 1
      ring
    _ ≤ exp (t*A) * exp (t * ((1+κ/16) * cost P m δ ρ j i)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = _ := by
      rw [← exp_add]
      unfold row
      rw [← sum_erase_add S _ hi]
      unfold t A
      congr 1
      ring

end ReserveProof

open ReserveProof

/-- Initial and one-step control of the reserve, and the safety
of every remaining position as long as the reserve is below one. -/
theorem reserve_bound : ReserveGoal := by
  intro I V _ _ _ b K κ η m δ ρ U C hb P
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := sum_le_sum (s := univ) fun j _ => initial C P j
    rw [sum_const, card_univ, nsmul_eq_mul] at h
    exact h
  · intro S s
    exact sum_nonneg fun _ _ => (exp_pos _).le
  · intro S s h j hj
    exact safe C hb P h j hj
  · intro S s i p Y hi hpri hp hy hd
    change av p (fun x => ∑ j ∈ S.erase i, row P m δ ρ (S.erase i) (fun t => s t + Y x t) j)
      ≤ ∑ j ∈ S, row P m δ ρ S s j
    rw [av_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i S)
      (fun _ _ _ => (exp_pos _).le))
    exact sum_le_sum fun j hj =>
      step C P s hi (hpri j (mem_of_mem_erase hj)) hp (hy j hj) (hd j hj)

end Ramsey.Transversal
