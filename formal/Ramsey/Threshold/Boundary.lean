module
public import Ramsey.Threshold.Influence

/-!
# A one-sided inside-boundary inequality on the biased Boolean cube

The proof establishes a functional inequality of Bobkov type with profile
`G t = t * √(1 - log t)` and the Euclidean norm of the downward differences.

* `two_point` proves the scalar estimate by elementary log bounds. The
  endpoint with the true bit carries the full jump, and the endpoint with
  the false bit carries none. The condition `p ≥ 1 / 2` is used here.
* `functional` iterates the scalar estimate by the triangle inequality.
  It uses the product averaging operator `FS.P` and the identity `FS.avg_P`.
* For a monotone indicator, `grad_sq_sum` identifies the sum of squared
  differences with `inside`. The hypothesis on its positive values then
  gives `B_bit` pointwise, including when the lower bound is zero.
* `profile_excess` converts the excess of the profile over the identity
  on `[0, 1 / 2]` to the desired square root of a logarithm.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.Threshold
namespace BB

open Function Finset

variable {p : ℝ}

/-! ## An elementary two-point inequality -/

/-- Square-root factor of the profile. -/
def H (x : ℝ) : ℝ := Real.sqrt (1 - Real.log x)

/-- Boundary profile, with values zero at zero and one at one. -/
def G (x : ℝ) : ℝ := x * H x

lemma H_one_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 1 ≤ H x := by
  apply Real.one_le_sqrt.mpr
  linarith only [Real.log_nonpos hx hx']

lemma H_sq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : H x ^ 2 = 1 - Real.log x :=
  Real.sq_sqrt (by linarith only [Real.log_nonpos hx hx'])

lemma G_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ G x := mul_nonneg hx (Real.sqrt_nonneg _)

lemma le_G {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : x ≤ G x :=
  le_mul_of_one_le_right hx (H_one_le hx hx')

lemma G_zero : G 0 = 0 := by simp [G]

lemma G_one : G 1 = 1 := by simp [G, H]

/-- Apply the log tangent at the square root, gaining a quadratic correction. -/
lemma log_correction {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    1 - x + (1 - x) ^ 2 / 4 ≤ -Real.log x := by
  have hr := Real.sq_sqrt hx.le
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hlog
  have h : (1 - x) ^ 2 ≤ (2 * (1 - Real.sqrt x)) ^ 2 := by
    have h' : 1 - x ≤ 2 * (1 - Real.sqrt x) := by
      linarith only [hr, sq_nonneg (1 - Real.sqrt x)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx') h' 2
  linarith only [hr, hlog, h]

/-- A lower estimate on the profile at the smaller endpoint. -/
lemma H_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    2 * H b ^ 2 + (1 - a / b) ≤ 2 * H b * H a := by
  have hb' := ha.trans_le hab
  have he := log_correction (div_pos ha hb') ((div_le_one hb').mpr hab)
  rw [Real.log_div ha.ne' hb'.ne'] at he
  have hsq : 1 ≤ H b ^ 2 := by
    rw [H_sq hb'.le hb]
    linarith only [Real.log_nonpos hb'.le hb]
  have hdiff : H a ^ 2 - H b ^ 2 = -(Real.log a - Real.log b) := by
    rw [H_sq ha.le (hab.trans hb), H_sq hb'.le hb]
    ring
  rw [← hdiff] at he
  apply le_of_sq_le_sq _ (by
    unfold H
    positivity)
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (H b)),
    mul_le_mul_of_nonneg_right hsq (sq_nonneg (1 - a / b))]

lemma G_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    4 * b * H b ^ 2 * a + 2 * a * (b - a) ≤ 4 * G b * G a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, G_zero]
  have hb' := h.trans_le hab
  have he := mul_le_mul_of_nonneg_left (H_lower h hab hb) (mul_nonneg ha hb'.le)
  have hcancel : b * (a / b) = a := mul_div_cancel₀ a hb'.ne'
  unfold G
  linarith only [he, congrArg (a * ·) hcancel]

/-- Upper logarithmic estimate at a point between the two endpoints.
The hyperbolic sine bound gives a quadratic expression in the endpoints. -/
lemma log_upper {t b : ℝ} (ht : 0 < t) (htb : t ≤ b) :
    2 * b * t * (Real.log b - Real.log t) ≤ b ^ 2 - t ^ 2 := by
  have hb := ht.trans_le htb
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg ((one_le_div ht).mpr htb))
  rw [Real.sinh_log (div_pos hb ht), Real.log_div hb.ne' ht.ne', inv_div] at h
  calc
    _ ≤ 2 * b * t * ((b / t - t / b) / 2) := by gcongr
    _ = _ := by field_simp

lemma G_upper {t b : ℝ} (ht : 0 < t) (htb : t ≤ b) (hb : b ≤ 1) :
    4 * G b * G t ≤ 4 * b * H b ^ 2 * t + (b ^ 2 - t ^ 2) := by
  have hb' := ht.trans_le htb
  have hu : 2 * H b * H t ≤ 2 * H b ^ 2 + (Real.log b - Real.log t) := by
    linarith only [sq_nonneg (H b - H t), H_sq ht.le (htb.trans hb), H_sq hb'.le hb]
  unfold G
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hb'.le ht.le), log_upper ht htb]

lemma root_gain {d A : ℝ} (hd : 0 ≤ d) (hdA : d ≤ A) :
    8 * A ^ 2 + 3 * d ^ 2 ≤ 8 * A * Real.sqrt (A ^ 2 + d ^ 2) := by
  have hA := hd.trans hdA
  have hs : d ^ 2 ≤ A ^ 2 := by gcongr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg d), sq_nonneg (d ^ 2)]

/-- One-sided two-point profile inequality for the biased bit. Only the
larger endpoint carries a derivative, with coefficient one. -/
lemma two_point (hp : 1 / 2 ≤ p) (hq : p < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    G (p * b + (1 - p) * a) ≤
      p * Real.sqrt (G b ^ 2 + (b - a) ^ 2) + (1 - p) * G a := by
  have hp' : 0 < p := by linarith
  have hq' := sub_pos.mpr hq
  rcases (ha.trans hab).eq_or_lt with hz | hb'
  · have ha' := ha.antisymm (hab.trans hz.ge)
    simp [← hz, ← ha', G_zero]
  let t := p * b + (1 - p) * a
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have htb : t ≤ b := by
    dsimp [t]
    linarith only [mul_le_mul_of_nonneg_left hab hq'.le]
  have hG := le_G hb'.le hb
  have hr := root_gain (sub_nonneg.mpr hab) (le_trans (sub_le_self b ha) hG)
  -- After multiplying by 8 G(b), the upper and lower estimates leave
  -- 2 (1 - p²) (b - a)². The square-root gain covers 3 p (b - a)².
  have hcoeff : 2 * (1 - p) * (1 + p) ≤ 3 * p := by
    linarith only [mul_nonneg (show 0 ≤ 2 * p - 1 by linarith)
      (show 0 ≤ p + 2 by positivity)]
  have hdiff : 2 * (b ^ 2 - t ^ 2) ≤ 4 * (1 - p) * a * (b - a) + 3 * p * (b - a) ^ 2 := by
    dsimp [t]
    linarith only [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (b - a))]
  apply le_of_mul_le_mul_left _ (show 0 < 8 * G b by
    have := hb'.trans_le hG
    positivity)
  have hu := G_upper ht htb hb
  have hl := mul_le_mul_of_nonneg_left (G_lower ha hab hb) hq'.le
  have hg := mul_le_mul_of_nonneg_left hr hp'.le
  have hbase : G b ^ 2 = b ^ 2 * H b ^ 2 := mul_pow _ _ _
  dsimp [t] at hu hdiff
  linarith only [hu, hl, hg, hdiff, congrArg (p * ·) hbase]

/-! ## The finite-dimensional triangle inequality -/

lemma triangle_pair {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (a b c d : ℝ) :
    Real.sqrt ((p * a + q * b) ^ 2 + (p * c + q * d) ^ 2) ≤
      p * Real.sqrt (a ^ 2 + c ^ 2) + q * Real.sqrt (b ^ 2 + d ^ 2) := by
  have ha := Real.sq_sqrt (show 0 ≤ a ^ 2 + c ^ 2 by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ b ^ 2 + d ^ 2 by positivity)
  have h : a * b + c * d ≤ Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ha, hb]
    linarith only [sq_nonneg (a * d - b * c)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hp hq),
    congrArg (p ^ 2 * ·) ha, congrArg (q ^ 2 * ·) hb]

variable {I : Type}

/-- Euclidean norm with one distinguished coordinate and the others indexed by `s`. -/
def N (s : Finset I) (a : ℝ) (u : I → ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + ∑ j ∈ s, u j ^ 2)

lemma N_mono (s : Finset I) (u : I → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    N s a u ≤ N s b u := by
  unfold N
  gcongr

variable [DecidableEq I]

lemma N_insert {i : I} {s : Finset I} (hi : i ∉ s) (a : ℝ) (u : I → ℝ) :
    N (insert i s) a u = N s (Real.sqrt (a ^ 2 + u i ^ 2)) u := by
  unfold N
  rw [sum_insert hi, Real.sq_sqrt (by positivity), add_assoc]

omit [DecidableEq I] in
lemma triangle {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (s : Finset I)
    (a b : ℝ) (u v : I → ℝ) :
    N s (p * a + q * b) (fun j => p * u j + q * v j) ≤
      p * N s a u + q * N s b v := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    simp only [N, sum_empty, add_zero, Real.sqrt_sq_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
  | @insert i s hi ih =>
    rw [N_insert hi, N_insert hi, N_insert hi]
    apply le_trans (N_mono s _ (Real.sqrt_nonneg _) (triangle_pair hp hq a b (u i) (v i)))
    exact ih _ _

/-! ## Iteration on the cube -/

/-- Difference in the direction of a false bit. -/
def grad (f : (I → Bool) → ℝ) (x : I → Bool) (j : I) : ℝ :=
  f x - f (update x j false)

/-- Profile and one-sided gradient combined in the Euclidean norm. -/
def B (s : Finset I) (f : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  N s (G (f x)) (grad f x)

lemma update_mono {x y : I → Bool} (hxy : x ≤ y) (i : I) {a b : Bool} (hab : a ≤ b) :
    update x i a ≤ update y i b := by
  intro j
  by_cases h : j = i
  · simpa only [h, update_self] using hab
  · simpa only [update_of_ne h] using hxy j

lemma P_mono (hp : 0 ≤ p) (hq : p ≤ 1) (i : I) {f : (I → Bool) → ℝ} (hf : Monotone f) :
    Monotone (FS.P p i f) := by
  intro x y h
  unfold FS.P
  exact add_le_add (mul_le_mul_of_nonneg_left (hf (update_mono h i le_rfl)) hp)
    (mul_le_mul_of_nonneg_left (hf (update_mono h i le_rfl)) (sub_nonneg.mpr hq))

lemma P_range (hp : 0 ≤ p) (hq : p ≤ 1) (i : I) {f : (I → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : I → Bool) :
    FS.P p i f x ∈ Set.Icc (0 : ℝ) 1 := by
  have hq' := sub_nonneg.mpr hq
  unfold FS.P
  constructor
  · exact add_nonneg (mul_nonneg hp (hf _).1) (mul_nonneg hq' (hf _).1)
  · exact (add_le_add (mul_le_mul_of_nonneg_left (hf _).2 hp)
      (mul_le_mul_of_nonneg_left (hf _).2 hq')).trans_eq (by ring)

lemma grad_P {j i : I} (hji : j ≠ i) (p : ℝ) (f : (I → Bool) → ℝ) (x : I → Bool) :
    grad (FS.P p i f) x j =
      p * grad f (update x i true) j + (1 - p) * grad f (update x i false) j := by
  simp only [grad, FS.P, update_comm hji]
  ring

lemma B_P {i : I} {s : Finset I} (hi : i ∉ s) (p : ℝ) (f : (I → Bool) → ℝ) (x : I → Bool) :
    B s (FS.P p i f) x = N s (G (FS.P p i f x))
      (fun j => p * grad f (update x i true) j + (1 - p) * grad f (update x i false) j) := by
  unfold B N
  congr 2
  apply sum_congr rfl
  intro j hj
  rw [grad_P (show j ≠ i from fun h => hi (h ▸ hj))]

lemma B_true {i : I} {s : Finset I} (hi : i ∉ s) (f : (I → Bool) → ℝ) (x : I → Bool) :
    B (insert i s) f (update x i true) =
      N s (Real.sqrt (G (f (update x i true)) ^ 2 +
        (f (update x i true) - f (update x i false)) ^ 2)) (grad f (update x i true)) := by
  rw [B, N_insert hi]
  simp only [grad, update_idem]

lemma B_false {i : I} {s : Finset I} (hi : i ∉ s) {f : (I → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : I → Bool) :
    B (insert i s) f (update x i false) =
      N s (G (f (update x i false))) (grad f (update x i false)) := by
  rw [B, N_insert hi]
  have hz : grad f (update x i false) i = 0 := by simp [grad]
  rw [hz, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq (G_nonneg (hf _).1)]

/-- Apply the two-point estimate to the profile coordinate, then use
the triangle inequality for all the remaining differences at once. -/
lemma B_step (hp : 1 / 2 ≤ p) (hq : p < 1) {i : I} {s : Finset I} (hi : i ∉ s)
    {f : (I → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hm : Monotone f)
    (x : I → Bool) :
    B s (FS.P p i f) x ≤ FS.P p i (B (insert i s) f) x := by
  have hp' : 0 ≤ p := by linarith
  have hq' := sub_nonneg.mpr hq.le
  have hle : f (update x i false) ≤ f (update x i true) :=
    hm (update_mono le_rfl i (Bool.false_le true))
  have htwo := two_point hp hq (hf _).1 hle (hf _).2
  rw [B_P hi]
  simp only [FS.P, B_true hi, B_false hi hf]
  apply le_trans (N_mono s _ (G_nonneg (P_range hp' hq.le i hf x).1) htwo)
  exact triangle hp' hq' _ _ _ _ _

variable [Fintype I]

/-- One-sided functional inequality on the biased cube. -/
lemma functional (hp : 1 / 2 ≤ p) (hq : p < 1)
    {s : Finset I} {f : (I → Bool) → ℝ} (h : FS.Depends s f)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hm : Monotone f) :
    G (avg p f) ≤ avg p (B s f) := by
  have hp' : 0 < p := by linarith
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨c, rfl⟩ := h.empty
    have hc : 0 ≤ G c := G_nonneg (hf (fun _ => false)).1
    unfold B
    simp only [N, sum_empty, add_zero, Real.sqrt_sq hc, FS.avg_const, le_refl]
  | @insert i s hi ih =>
    have hprev := ih (h.avgBit p) (P_range hp'.le hq.le i hf) (P_mono hp'.le hq.le i hm)
    rw [FS.avg_P] at hprev
    apply hprev.trans
    rw [← FS.avg_P p i (B (insert i s) f)]
    exact FS.avg_mono hp' hq (B_step hp hq hi hf hm)

/-! ## Indicators and a gap in the inside degree -/

lemma bit_mono : Monotone bit := by
  rintro (_ | _) (_ | _) h <;> simp_all [bit, Bool.false_lt_true.not_ge]

omit [DecidableEq I] [Fintype I] in
lemma bit_range (f : (I → Bool) → Bool) (x : I → Bool) :
    FS.asReal f x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold FS.asReal
  cases f x <;> simp [bit]

omit [DecidableEq I] [Fintype I] in
lemma G_bit (f : (I → Bool) → Bool) (x : I → Bool) :
    G (FS.asReal f x) = FS.asReal f x := by
  unfold FS.asReal
  cases f x <;> simp [bit, G_zero, G_one]

omit [Fintype I] in
lemma grad_bit_sq {f : (I → Bool) → Bool} (hm : Monotone f) (x : I → Bool) (i : I) :
    grad (FS.asReal f) x i ^ 2 = grad (FS.asReal f) x i := by
  have hx : update x i false ≤ x := by
    intro j
    by_cases h : j = i
    · simp [h]
    · rw [update_of_ne h]
  have he := hm hx
  unfold grad FS.asReal
  cases h : f x <;> cases h' : f (update x i false) <;>
    simp_all [bit, Bool.false_lt_true.not_ge]

lemma grad_sq_sum {f : (I → Bool) → Bool} (hm : Monotone f) (x : I → Bool) :
    ∑ i, grad (FS.asReal f) x i ^ 2 = inside f x := by
  exact sum_congr rfl (fun i _ => grad_bit_sq hm x i)

lemma inside_nonneg {f : (I → Bool) → Bool} (hm : Monotone f) (x : I → Bool) :
    0 ≤ inside f x := by
  rw [← grad_sq_sum hm]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma root_gap {d x z : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hz : 0 ≤ z) (h : 0 < x → d ≤ x) :
    Real.sqrt d * Real.sqrt (z ^ 2 + x) ≤ Real.sqrt d * z + x := by
  have hs : d * x ≤ x ^ 2 := by
    rcases hx.eq_or_lt with he | he
    · simp [← he]
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h he) hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hd, Real.sq_sqrt (by positivity), add_sq, mul_pow, Real.sq_sqrt hd]
  linarith only [hs, show 0 ≤ Real.sqrt d * z * x by positivity]

lemma B_bit {f : (I → Bool) → Bool} (hm : Monotone f) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, 0 < inside f x → d ≤ inside f x) (x : I → Bool) :
    Real.sqrt d * B univ (FS.asReal f) x ≤ Real.sqrt d * FS.asReal f x + inside f x := by
  rw [B, N, grad_sq_sum hm, G_bit]
  exact root_gap hd (inside_nonneg hm x) (bit_range f x).1 (h x)

/-- The small-measure assumption gives a uniform lower bound for the profile excess.
For positive `t` the quadratic correction at one half gives `-log t ≥ 9 / 16`. -/
lemma profile_excess {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    t + 1 / 3 * t * Real.sqrt (-Real.log t) ≤ G t := by
  rcases ht.eq_or_lt with he | he
  · simp [← he, G_zero]
  have hlog : 9 / 16 ≤ -Real.log t := by
    have hu := log_correction he (by linarith)
    have hs : (1 / 2 : ℝ) ^ 2 ≤ (1 - t) ^ 2 := by
      gcongr
      linarith
    linarith
  have hz : 3 / 4 ≤ Real.sqrt (-Real.log t) :=
    Real.le_sqrt_of_sq_le (by linarith only [hlog])
  have h : 1 + Real.sqrt (-Real.log t) / 3 ≤ H t := by
    apply Real.le_sqrt_of_sq_le
    linarith only [Real.sq_sqrt (show 0 ≤ -Real.log t by linarith),
      mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg (-Real.log t))]
  unfold G
  linarith only [mul_le_mul_of_nonneg_left h ht]

/-- Inside-boundary estimate for monotone Boolean functions. -/
lemma boolean_bound (hp : 1 / 2 ≤ p) (hq : p < 1)
    {f : (I → Bool) → Bool} (hm : Monotone f) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, 0 < inside f x → d ≤ inside f x) (hsmall : prob p f ≤ 1 / 2) :
    1 / 3 * Real.sqrt d * prob p f * Real.sqrt (-Real.log (prob p f)) ≤ avg p (inside f) := by
  have hp' : 0 < p := by linarith
  have hu : FS.Depends univ (FS.asReal f) := by
    intro x y he
    exact congrArg _ (funext fun i => he i (mem_univ i))
  have hfun := functional hp hq hu (bit_range f) (bit_mono.comp hm)
  have hpos : 0 ≤ prob p f := FS.avg_nonneg hp' hq (fun x => (bit_range f x).1)
  have hlow := mul_le_mul_of_nonneg_left ((profile_excess hpos hsmall).trans hfun)
    (Real.sqrt_nonneg d)
  have hhigh := FS.avg_mono hp' hq (B_bit hm hd h)
  rw [FS.mul_avg, FS.avg_add, FS.mul_avg] at hhigh
  rw [show avg p (FS.asReal f) = prob p f from rfl] at hhigh
  linarith only [hlow, hhigh]

end BB

/-- The one-sided boundary estimate holds with the absolute constant one third. -/
theorem boundary_bound : BoundaryGoal := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  intro I _ _ p f d hp hq hm hd h hsmall
  exact BB.boolean_bound hp hq hm hd h hsmall

end Ramsey.Threshold
