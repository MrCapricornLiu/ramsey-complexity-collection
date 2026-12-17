module
public import Ramsey.CoreFlow.Moment

/-! # Mean raw expense of a surviving label -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix
open Real (exp)

variable {I V : Type}
  {W B : Table I V} {k A η D θ τ L M H : ℝ} {x z : I → V} {p b : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I} {π : I → ℕ} {i j l : I}

variable [Fintype V]

variable [Fintype I]
local notation "n" => Fintype.card I
local notation "J" => exp (θ+4*(n:ℝ)*tilt θ)

theorem raw_term (hW : Integral W B) (hp : ∀ j ∈ S, Dist (p j) k)
    (v y : V) (hθ : 0 ≤ θ) (hb : b j v ≤ L) :
    let U := before π (S.erase i) j
    let f := forecast W B p U j v
    let g := forecast W B (raw W p i y) U j v
    let t := θ * (b j v - L) + tilt θ * f
    W j i v y * exp (expo W B (raw W p i y) (addMark B b i y) π (S.erase i) θ L j v)
      ≤ exp t * (W j i v y * exp (θ * B i j y v)) +
        (2 * J * tilt θ) * |g-f| := by
  intro U f g t
  let a := expo W B (raw W p i y) (addMark B b i y) π (S.erase i) θ L j v
  let c := t + θ * B i j y v
  have ha : a = θ * (b j v + B i j y v - L) + tilt θ * g := rfl
  have hc : a - c = tilt θ * (g-f) := by rw [ha]; unfold c t; ring
  have h0 := tilt_nonneg hθ
  have he : a ≤ θ + 4*(n:ℝ)*tilt θ := by
    have hg : g ≤ 4 * (n:ℝ) := raw_bound hW
      (fun l hl => hp l (mem_of_mem_erase (before_spec _ _ _ hl))) _ _ _ _
    have h : b j v + B i j y v - L ≤ 1 := by
      linarith only [hb,(hW.bounds i j y v).2.1]
    rw [ha]
    linarith only [mul_le_mul_of_nonneg_left hg h0,mul_le_mul_of_nonneg_left h hθ]
  have h := exp_shift (c:=c) he
  rw [hc,abs_mul,abs_of_nonneg h0,show c = t+θ*B i j y v from rfl,Real.exp_add] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (hW.wt.lo _ _ _ _))
  have hd := mul_le_mul_of_nonneg_right (hW.wt.hi j i v y)
    (by positivity : 0 ≤ J * (tilt θ * |g-f|))
  linarith only [hd]

theorem raw_credit (hW : Integral W B) (hc : CutAll W k η D)
    (hs : Safe p b H L k S) (he : 0 ≤ η+D*k)
    (hf : First S π i) (hj : j ∈ S.erase i) (v : V) (hθ : 0 ≤ θ) :
    (∑ y, p i y * credit W B (raw W p i y) (addMark B b i y) π (S.erase i) θ L j v) ≤
    credit W B p b π S θ L j v +
      p j v * (J * (|(∑ y, p i y * W i j y v)-1| + 4*(n:ℝ)*tilt θ*(η+D*k))) := by
  by_cases h : p j v = 0
  · simp [credit,raw,h]
  have h0 := tilt_nonneg hθ
  have hi := hs.prob i hf.key
  have hb := hs.stop j (mem_of_mem_erase hj) v h
  have hp := (hs.prob j (mem_of_mem_erase hj)).nonneg v
  let U := before π (S.erase i) j
  let f := forecast W B p U j v
  let g := fun y => forecast W B (raw W p i y) U j v
  let t := θ * (b j v - L) + tilt θ * f
  let Z := fun y => W j i v y * exp (θ * B i j y v)
  have hg : (∑ y, p i y * |g y - f|) ≤ 2*n*(η+D*k) :=
    move_sum hW hc hi (U:=U)
      (fun l hl => hs.prob l (mem_of_mem_erase (before_spec _ _ _ hl)))
      (by simp [U,before]) he j v
  calc
    _ ≤ p j v * ∑ y, p i y * (exp t * Z y + (2 * J * tilt θ) * |g y - f|) := by
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      rw [credit,raw,mul_assoc,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (raw_term hW hs.prob v y hθ hb) (hi.nonneg _)) hp
    _ = p j v * (exp t * (∑ y, p i y * Z y) +
        (2 * J * tilt θ) * ∑ y, p i y * |g y - f|) := by
      simp only [mul_sum,mul_add,sum_add_distrib,mul_left_comm (p i _) (exp t),
         mul_left_comm (p i _) (2 * J * tilt θ)]
    _ ≤ _ := by
      rw [credit,← mul_add]
      apply mul_le_mul_of_nonneg_left _ hp
      have ht : exp t * (∑ y, p i y * Z y) ≤
          exp (expo W B p b π S θ L j v) + J * |(∑ y, p i y * W i j y v)-1| :=
        factor_moment hW hs.prob hf hj v hθ hb
      linarith only [ht,mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*J*tilt θ)]

end Ramsey.CoreFlow
