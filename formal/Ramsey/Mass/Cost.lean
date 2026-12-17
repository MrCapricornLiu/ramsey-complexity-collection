module
public import Ramsey.Mass.Shift

@[expose] public section

/-! # An amortized bound for updating a single remaining position

Truncation increases a linear deficit but decreases a quadratic term
by at least as much. The compensation for R comes from comparing the
new quadratic weight U with the old one Q.
-/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

variable {V : Type} [Fintype V] {D : V → V → Prop} {B δ K : ℝ}
    {w v U Q : V → ℝ}

def cost (B : ℝ) (w U : V → ℝ) : ℝ :=
  B * missed w + 𝔼 y, (w y)^2 * U y

def offset (v : V → ℝ) (A : Patch D δ) : ℝ :=
  𝔼 y, excess v (fun x => A.R x y)

theorem missed_nn (w : V → ℝ) : 0 ≤ missed w := le_max_right _ _
theorem offset_nn (v : V → ℝ) (A : Patch D δ) : 0 ≤ offset v A :=
  expect_nonneg fun _ _ => le_max_right _ _

theorem cost_ge (hU : ∀ y, 1 ≤ U y) : B * missed w ≤ cost B w U := by
  exact le_add_of_nonneg_right (expect_nonneg fun y _ =>
    mul_nonneg (sq_nonneg _) (zero_le_one.trans (hU y)))

theorem av_offset [Nonempty V] (a : Draw v) (hB : 0 ≤ B) (hv : Box v B) (hw : Box w B)
    (A : Patch D δ) {D' : V → V → Prop} (A' : Patch D' δ) :
    av a (fun x => offset (step B w A x) A') ≤ offset w A' + 2 * B^2 * δ := by
  have h := expect_le_expect (s:=univ) fun y _ =>
    av_excess_shift (w:=w) (f:=fun z => A'.R z y) a hB hv hw A (fun z => A'.rbox z y)
  rw [expect_add_distrib] at h
  rw [Fintype.expect_const] at h
  unfold offset
  rw [av_mean]
  exact h

private theorem clips {u t : ℝ} (hB : 0 ≤ B) (ht : 1 ≤ t) :
    B*(u-min B u)+(min B u)^2*t ≤ u^2*t := by
  rcases le_total B u with hu|hu
  · rw [min_eq_left hu]
    have h : B * (u-B) ≤ u^2 - B^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left ht (by nlinarith : 0 ≤ u^2-B^2)]
  · rw [min_eq_right hu]
    simp

private theorem truncate (hB : 0 ≤ B) (hU : ∀ y, 1 ≤ U y) (w : V → ℝ)
    (A : Patch D δ) (x : V) :
    cost B (step B w A x) U ≤
    B * missed w + B * |diff w A x| + (𝔼 y, (w y * A.W x y)^2 * U y) := by
  let L := 𝔼 y, (w y * A.W x y - step B w A x y)
  have hl : 0 ≤ L := expect_nonneg fun _ _ => sub_nonneg.mpr (min_le_right _ _)
  have hm : missed (step B w A x) ≤ missed w + |diff w A x| + L := by
    apply max_le
    · have h₁ : 3/4 - (𝔼 y, w y) ≤ missed w := le_max_left _ _
      have h₂ := neg_le_abs (diff w A x)
      have he : (𝔼 y, w y) + diff w A x = (𝔼 y, w y*A.W x y) := by
        rw [diff,← expect_add_distrib]
        exact expect_congr rfl fun y _ => by ring
      unfold L
      rw [expect_sub_distrib]
      linarith only [he,h₁,h₂]
    · exact add_nonneg (add_nonneg (missed_nn _) (abs_nonneg _)) hl
  have h := expect_le_expect (s:=univ) fun y _ => clips (u:=w y*A.W x y) hB (hU y)
  rw [expect_add_distrib,← mul_expect] at h
  change B*L + (𝔼 y, step B w A x y ^2 * U y) ≤ _ at h
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hm hB,h]

private theorem square_point (a : Draw v) (hw : Box w B)
    (hU : Box U K) (A : Patch D δ) (y : V)
    (hQ : w y ≠ 0 → U y * (1+4*(𝔼 x, A.R x y)) ≤ Q y) :
    av a (fun x => (w y * A.W x y)^2 * U y) ≤
      w y ^2 * Q y + av a (fun x => w y ^2 * U y * (A.W x y-1)) +
      4 * B^2 * K * excess v (fun x => A.R x y) := by
  let E := excess v (fun x => A.R x y)
  let r := 𝔼 x, A.R x y
  have hr : av a (fun x => A.R x y) ≤ 2*(r+E) := by
    have h : (𝔼 x, v x*A.R x y) - r ≤ E := le_max_left _ _
    refine le_trans (b:=𝔼 x, 2 * (v x * A.R x y)) (expect_le_expect fun x _ => ?_) ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (a.hi x) (A.lo x y)
    rw [← mul_expect]
    linarith only [h]
  have hn : 0 ≤ w y ^2 * U y := mul_nonneg (sq_nonneg _) (hU y).1
  have hh : w y ^2 * U y ≤ B^2*K :=
    mul_le_mul (pow_le_pow_left₀ (hw y).1 (hw y).2 2) (hU y).2 (hU y).1 (sq_nonneg _)
  have hq : w y ^2 * U y * (1+4*r) ≤ w y ^2 * Q y := by
    by_cases h : w y = 0
    · simp [h]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ h) (sq_nonneg _)
  have hx (x : V) :
      (w y * A.W x y)^2 * U y ≤ w y ^2 * U y + w y ^2 * U y * (A.W x y-1)
        + 2 * (w y ^2 * U y) * A.R x y := by
    linarith only [mul_le_mul_of_nonneg_left (A.sq x y) hn]
  have hm := av_mono a hx
  rw [av_add,av_add,av_const,av_mul _ (2*(w y^2*U y))] at hm
  change _ ≤ _ + 4 * B^2 * K * E
  linarith only [hm,hq,mul_le_mul_of_nonneg_left hr hn,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ E from le_max_right _ _)]

theorem av_cost (a : Draw v) (hB : 0 ≤ B) (hK : 1 ≤ K) (hd : 0 ≤ δ)
    (hv : Box v B) (hw : Box w B) (hU : ∀ y, 1 ≤ U y ∧ U y ≤ K)
    (A : Patch D δ) (hQ : ∀ y, w y ≠ 0 → U y * (1+4*(𝔼 x, A.R x y)) ≤ Q y) :
    av a (fun x => cost B (step B w A x) U) ≤
      cost B w Q + 4 * B^3 * K * δ + 4 * B^2 * K * offset v A := by
  have hu : Box U K := fun y => ⟨zero_le_one.trans (hU y).1,(hU y).2⟩
  have hf : Box (fun y => w y ^2 * U y) (B^2*K) := fun y =>
    ⟨mul_nonneg (sq_nonneg _) (hu y).1,
      mul_le_mul (pow_le_pow_left₀ (hw y).1 (hw y).2 2) (hu y).2 (hu y).1 (sq_nonneg _)⟩
  have h₀ := av_mono a (truncate hB (fun y => (hU y).1) w A)
  rw [av_add,av_add,av_const,av_mul] at h₀
  have h₁ : av a (fun x => |diff w A x|) ≤ 2*B*(B*δ) := av_cut a hB hv A.cut hB hw
  let f := fun y => w y ^2 * U y
  have h₂ : av a (fun x => diff f A x) ≤ 2*B*(B^2*K*δ) := by
    exact (av_mono a fun x => le_abs_self (diff f A x)).trans
      (av_cut a hB hv A.cut (by have := zero_le_one.trans hK; positivity) hf)
  have h₃ := expect_le_expect (s:=univ) fun y _ => square_point a hw hu A y (hQ y)
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← av_mean,← av_mean] at h₃
  have h₄ : 0 ≤ B^3*δ*(K-1) := mul_nonneg (by positivity) (by linarith)
  unfold cost at h₀
  unfold cost offset
  dsimp only [f,diff] at h₂
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ hB,h₂,h₃,h₄]

end Ramsey.Mass
