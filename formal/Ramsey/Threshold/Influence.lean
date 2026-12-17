module
public import Ramsey.Threshold.Challenge

/-!
# An influence bound on an arbitrarily biased Boolean cube

The proof uses the entropy method of Falik and Samorodnitsky, recursively
averaging out one coordinate at a time. All norms and entropies in the proof
are finite sums with the product weights in the challenge.

* `log_sobolev` controls the entropy of a square by the sum of squared jumps.
  Taking the root mean square over one bit preserves the second moment and
  contracts the other jumps in the mean-square norm.
* `ent_lower` bounds a second moment times `log (1 / b)` by the entropy
  plus half the first absolute moment when that first moment is at most `b`.
* `variance_bound` combines these estimates for each successive difference.
  Orthogonality accounts for all second differences in the induction.
* `boolean_bound` specializes the result using that each jump has absolute
  value zero or one.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.Threshold
namespace FS

open Function Finset

variable {I : Type} {p : ℝ}

section Expectation

variable [Fintype I]

lemma weight_nonneg (hp : 0 < p) (hq : p < 1) (x : I → Bool) :
    0 ≤ weight p x := by
  apply prod_nonneg
  intro i _
  unfold mass
  split <;> linarith

lemma avg_mono (hp : 0 < p) (hq : p < 1) {f g : (I → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (weight_nonneg hp hq x)

lemma avg_nonneg (hp : 0 < p) (hq : p < 1) {f : (I → Bool) → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ avg p f :=
  sum_nonneg fun x _ => mul_nonneg (weight_nonneg hp hq x) (h x)

lemma avg_const (p c : ℝ) : avg (I := I) p (fun _ => c) = c := by
  have hw : ∑ x : I → Bool, weight p x = 1 := by
    unfold weight
    rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun _ b => mass p b)]
    simp [mass]
  unfold avg
  rw [← sum_mul, hw, one_mul]

lemma avg_add (p : ℝ) (f g : (I → Bool) → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub (p : ℝ) (f g : (I → Bool) → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_mul (p c : ℝ) (f : (I → Bool) → ℝ) :
    avg p (fun x => f x * c) = avg p f * c := by
  simp only [avg, sum_mul, mul_assoc]

lemma mul_avg (p c : ℝ) (f : (I → Bool) → ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by
  simp only [avg, mul_sum, mul_left_comm c]

/-- Second moment with respect to the product measure. -/
def energy (p : ℝ) (f : (I → Bool) → ℝ) : ℝ := avg p fun x => f x ^ 2

/-- First absolute moment with respect to the product measure. -/
def L1 (p : ℝ) (f : (I → Bool) → ℝ) : ℝ := avg p fun x => |f x|

lemma energy_nonneg (hp : 0 < p) (hq : p < 1) (f : (I → Bool) → ℝ) :
    0 ≤ energy p f := avg_nonneg hp hq fun _ => sq_nonneg _

lemma L1_nonneg (hp : 0 < p) (hq : p < 1) (f : (I → Bool) → ℝ) :
    0 ≤ L1 p f := avg_nonneg hp hq fun _ => abs_nonneg _

end Expectation

/-! ## Averaging and differencing over a single bit -/

variable [DecidableEq I]

/-- Average over the two values of one bit. -/
def P (p : ℝ) (i : I) (f : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  p * f (update x i true) + (1 - p) * f (update x i false)

/-- Difference between the two restrictions of a function. -/
def D (i : I) (f : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  f (update x i true) - f (update x i false)

/-- Dependence on a set of coordinates, used to induct without changing cube type. -/
def Depends (s : Finset I) (f : (I → Bool) → ℝ) : Prop :=
  ∀ x y : I → Bool, (∀ j ∈ s, x j = y j) → f x = f y

omit [DecidableEq I] in
lemma Depends.empty {f : (I → Bool) → ℝ} (h : Depends ∅ f) :
    ∃ c, f = fun _ => c :=
  ⟨f (fun _ => false), funext fun x => h x _ (by simp)⟩

lemma Depends.restrict {s : Finset I} {i : I} {f : (I → Bool) → ℝ}
    (h : Depends (insert i s) f) (x y : I → Bool) (he : ∀ j ∈ s, x j = y j) (a : Bool) :
    f (update x i a) = f (update y i a) := by
  apply h
  intro j hj
  by_cases hji : j = i
  · simp [hji]
  · rw [update_of_ne hji, update_of_ne hji]
    exact he j ((mem_insert.mp hj).resolve_left hji)

lemma Depends.avgBit {s : Finset I} {i : I} {f : (I → Bool) → ℝ}
    (h : Depends (insert i s) f) (p : ℝ) : Depends s (P p i f) := by
  intro x y he
  unfold P
  rw [h.restrict x y he true, h.restrict x y he false]

lemma Depends.diff {s : Finset I} {i : I} {f : (I → Bool) → ℝ}
    (h : Depends (insert i s) f) : Depends s (D i f) := by
  intro x y he
  unfold D
  rw [h.restrict x y he true, h.restrict x y he false]

lemma D_P {i j : I} (hji : j ≠ i) (p : ℝ) (f : (I → Bool) → ℝ) :
    D j (P p i f) = P p i (D j f) := by
  funext x
  simp only [D, P, update_comm hji]
  ring

lemma D_D {i j : I} (hji : j ≠ i) (f : (I → Bool) → ℝ) :
    D j (D i f) = D i (D j f) := by
  funext x
  simp only [D, update_comm hji]
  ring

variable [Fintype I]

lemma weight_update (p : ℝ) (x : I → Bool) (i : I) (a : Bool) :
    weight p (update x i a) * mass p (x i) = weight p x * mass p a := by
  unfold weight
  rw [← mul_prod_erase _ (fun j => mass p (update x i a j)) (mem_univ i),
      ← mul_prod_erase _ (fun j => mass p (x j)) (mem_univ i), update_self]
  have he : ∏ j ∈ univ.erase i, mass p (update x i a j) =
      ∏ j ∈ univ.erase i, mass p (x j) := by
    apply prod_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [he]
  ring

/-- Re-express the sum using the local decidable equality instance on `I`. -/
lemma avg_eq (p : ℝ) (f : (I → Bool) → ℝ) : avg p f = ∑ x, weight p x * f x := by
  unfold avg
  congr 2
  exact Subsingleton.elim _ _

/-- Swap coordinate `i` with an independent bit of the same bias. -/
lemma avg_P (p : ℝ) (i : I) (f : (I → Bool) → ℝ) : avg p (P p i f) = avg p f := by
  let swapBit : (I → Bool) × Bool → (I → Bool) × Bool := fun z =>
    (update z.1 i z.2, z.1 i)
  have hs : Involutive swapBit := by
    rintro ⟨x, a⟩
    simp [swapBit, update_idem, update_eq_self]
  let F : (I → Bool) × Bool → ℝ := fun z => weight p z.1 * mass p z.2 * f z.1
  calc
    avg p (P p i f) = ∑ z, F ((hs.toPerm swapBit) z) := by
      rw [avg_eq, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [Fintype.sum_bool]
      change weight p x * P p i f x = F (swapBit (x, true)) + F (swapBit (x, false))
      dsimp [F, swapBit, P]
      rw [weight_update, weight_update]
      simp only [mass, Bool.false_eq_true, ite_true, ite_false]
      ring
    _ = ∑ z, F z := Equiv.sum_comp _ _
    _ = avg p f := by
      rw [avg_eq, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [Fintype.sum_bool]
      dsimp [F, mass]
      ring

/-- Orthogonal splitting of a second moment. -/
lemma energy_split (p : ℝ) (i : I) (f : (I → Bool) → ℝ) :
    energy p f = energy p (P p i f) + p * (1 - p) * energy p (D i f) := by
  unfold energy
  rw [← avg_P p i (fun x => f x ^ 2), ← mul_avg, ← avg_add]
  congr 1
  funext x
  unfold P D
  ring

lemma L1_P (hp : 0 < p) (hq : p < 1) (i : I) (f : (I → Bool) → ℝ) :
    L1 p (P p i f) ≤ L1 p f := by
  unfold L1
  rw [← avg_P p i (fun x => |f x|)]
  apply avg_mono hp hq
  intro x
  unfold P
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (sub_pos.mpr hq)]

/-! ## Two-point estimates -/

def phi (t : ℝ) : ℝ := t * Real.log t

lemma phi_le {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    m * (phi x - x * Real.log m) ≤ x * (x - m) := by
  rcases hx.eq_or_lt with hx | hx
  · simp [← hx, phi]
  unfold phi
  rw [← mul_sub, ← Real.log_div hx.ne' hm.ne']
  calc
    _ ≤ m * (x * (x / m - 1)) := by
      gcongr
      exact Real.log_le_sub_one_of_pos (div_pos hx hm)
    _ = _ := by field_simp

/-- Above the mean one can use `log t ≤ sinh (log t)`. This gives the
extra slack needed for a final constant of one. -/
lemma phi_le_strong {x m : ℝ} (hx : m ≤ x) (hm : 0 < m) :
    m * (phi x - x * Real.log m) ≤ (x ^ 2 - m ^ 2) / 2 := by
  have hx' := hm.trans_le hx
  have ht : 1 ≤ x / m := (one_le_div hm).mpr hx
  have hs := Real.self_le_sinh_iff.mpr (Real.log_nonneg ht)
  rw [Real.sinh_log (div_pos hx' hm)] at hs
  unfold phi
  rw [← mul_sub, ← Real.log_div hx'.ne' hm.ne']
  calc
    _ ≤ m * (x * ((x / m - (x / m)⁻¹) / 2)) := by gcongr
    _ = _ := by
      rw [inv_div]
      field_simp

/-- The coefficient of the squared jump in the two-point entropy estimate. -/
def coeff (p : ℝ) : ℝ := 1 - p * (1 - p) / 2

lemma coeff_nonneg (p : ℝ) : 0 ≤ coeff p := by
  unfold coeff
  linarith only [sq_nonneg (2 * p - 1)]

/-- The entropy of the square on a biased bit is bounded by the squared jump
with a factor `1 - p * (1 - p) / 2`. -/
lemma phi_pair (hp : 0 < p) (hq : p < 1) (a b : ℝ) :
    p * phi (a ^ 2) + (1 - p) * phi (b ^ 2) ≤
      phi (p * a ^ 2 + (1 - p) * b ^ 2) + coeff p * (a - b) ^ 2 := by
  have hq' := sub_pos.mpr hq
  let m := p * a ^ 2 + (1 - p) * b ^ 2
  by_cases hz : a = 0 ∧ b = 0
  · simp [hz.1, hz.2, phi]
  have hm : 0 < m := by
    dsimp [m]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h => hz ⟨ha, h⟩
      positivity
    · positivity
  have hav : m ≤ a ^ 2 ∨ m ≤ b ^ 2 := by
    rcases le_total (a ^ 2) (b ^ 2) with h | h
    · right
      dsimp [m]
      linarith only [mul_le_mul_of_nonneg_left h hp.le]
    · left
      dsimp [m]
      linarith only [mul_le_mul_of_nonneg_left h hq'.le]
  rw [← sub_le_iff_le_add']
  apply le_of_mul_le_mul_left _ hm
  change m * (_ - m * Real.log m) ≤ _
  calc
    _ ≤ coeff p * (p * (1 - p) * (a ^ 2 - b ^ 2) ^ 2) := by
      -- Use the sharper inequality on the larger square. In each case
      -- the residual is an explicit nonnegative multiple of the squared gap.
      rcases hav with h | h
      · have ha := mul_le_mul_of_nonneg_left (phi_le_strong h hm) hp.le
        have hb := mul_le_mul_of_nonneg_left (phi_le (sq_nonneg b) hm) hq'.le
        dsimp [m, coeff] at ha hb ⊢
        linarith only [ha, hb, mul_nonneg (mul_nonneg hp.le (pow_nonneg hq'.le 3))
          (sq_nonneg (a ^ 2 - b ^ 2))]
      · have ha := mul_le_mul_of_nonneg_left (phi_le (sq_nonneg a) hm) hp.le
        have hb := mul_le_mul_of_nonneg_left (phi_le_strong h hm) hq'.le
        dsimp [m, coeff] at ha hb ⊢
        linarith only [ha, hb, mul_nonneg (mul_nonneg hq'.le (pow_nonneg hp.le 3))
          (sq_nonneg (a ^ 2 - b ^ 2))]
    _ ≤ _ := by
      rw [mul_left_comm m]
      apply mul_le_mul_of_nonneg_left _ (coeff_nonneg p)
      dsimp [m]
      linarith only [sq_nonneg ((a - b) * (p * a - (1 - p) * b))]

/-- Reverse triangle inequality for the weighted two-point Euclidean norm. -/
lemma sqrt_pair (hp : 0 < p) (hq : p < 1) (a b c d : ℝ) :
    (Real.sqrt (p * a ^ 2 + (1 - p) * b ^ 2) - Real.sqrt (p * c ^ 2 + (1 - p) * d ^ 2)) ^ 2 ≤
      p * (a - c) ^ 2 + (1 - p) * (b - d) ^ 2 := by
  have hq' := sub_pos.mpr hq
  have ha := Real.sq_sqrt (show 0 ≤ p * a ^ 2 + (1 - p) * b ^ 2 by positivity)
  have hc := Real.sq_sqrt (show 0 ≤ p * c ^ 2 + (1 - p) * d ^ 2 by positivity)
  have h : p * a * c + (1 - p) * b * d ≤
      Real.sqrt (p * a ^ 2 + (1 - p) * b ^ 2) * Real.sqrt (p * c ^ 2 + (1 - p) * d ^ 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ha, hc]
    linarith only [mul_nonneg (mul_nonneg hp.le hq'.le) (sq_nonneg (a * d - b * c))]
  linarith only [ha, hc, h]

/-! ## A logarithmic Sobolev inequality by induction on the coordinates -/

/-- Entropy of the square of a real function. -/
def ent (p : ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  avg p (fun x => phi (f x ^ 2)) - phi (energy p f)

/-- Root mean square over one bit. -/
def R (p : ℝ) (i : I) (f : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  Real.sqrt (P p i (fun y => f y ^ 2) x)

omit [Fintype I] in
lemma Depends.rms {s : Finset I} {i : I} {f : (I → Bool) → ℝ}
    (h : Depends (insert i s) f) (p : ℝ) : Depends s (R p i f) := by
  intro x y he
  simp only [R, P, h.restrict x y he true, h.restrict x y he false]

omit [Fintype I] in
lemma R_sq (hp : 0 < p) (hq : p < 1) (i : I) (f : (I → Bool) → ℝ) (x : I → Bool) :
    R p i f x ^ 2 = P p i (fun y => f y ^ 2) x := by
  apply Real.sq_sqrt
  have := sub_pos.mpr hq
  unfold P
  positivity

lemma energy_R (hp : 0 < p) (hq : p < 1) (i : I) (f : (I → Bool) → ℝ) :
    energy p (R p i f) = energy p f := by
  simp only [energy, R_sq hp hq, avg_P]

lemma energy_D_R (hp : 0 < p) (hq : p < 1) {i j : I} (hji : j ≠ i)
    (f : (I → Bool) → ℝ) :
    energy p (D j (R p i f)) ≤ energy p (D j f) := by
  unfold energy
  rw [← avg_P p i (fun x => D j f x ^ 2)]
  apply avg_mono hp hq
  intro x
  simp only [D, R, P, update_comm hji]
  exact sqrt_pair hp hq _ _ _ _

lemma ent_step (hp : 0 < p) (hq : p < 1) (i : I) (f : (I → Bool) → ℝ) :
    ent p f ≤ coeff p * energy p (D i f) + ent p (R p i f) := by
  unfold ent
  rw [energy_R hp hq, ← add_sub_assoc, add_comm (_ * energy _ _)]
  apply sub_le_sub_right
  unfold energy
  rw [← avg_P p i (fun x => phi (f x ^ 2)), ← mul_avg, ← avg_add]
  apply avg_mono hp hq
  intro x
  rw [R_sq hp hq]
  exact phi_pair hp hq _ _

/-- A logarithmic Sobolev bound in terms of the full squared jump on each edge. -/
lemma log_sobolev (hp : 0 < p) (hq : p < 1) {s : Finset I} {f : (I → Bool) → ℝ}
    (h : Depends s f) : ent p f ≤ ∑ j ∈ s, coeff p * energy p (D j f) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨c, rfl⟩ := h.empty
    simp [ent, energy, avg_const]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine (ent_step hp hq i f).trans (add_le_add le_rfl ?_)
    refine (ih (h.rms p)).trans (sum_le_sum ?_)
    intro j hj
    exact mul_le_mul_of_nonneg_left
      (energy_D_R hp hq (fun hji : j = i => hi (hji ▸ hj)) f) (coeff_nonneg p)

/-! ## A lower entropy estimate adapted to the influence threshold -/

/-- A logarithmic tangent evaluated at a scale independent of the input value. -/
lemma log_tangent {b v : ℝ} (hb : 0 < b) (hv : 0 < v) (u : ℝ) :
    u ^ 2 * Real.log (1 / b) ≤
      (phi (u ^ 2) - u ^ 2 * Real.log v) + 2 * Real.sqrt (v / b) * |u| - 2 * u ^ 2 := by
  by_cases hu : u = 0
  · simp [hu, phi]
  have hu' := abs_pos.mpr hu
  have hvb := div_pos hv hb
  have ht := Real.sqrt_pos.mpr hvb
  have hl : Real.log (1 / b) = Real.log (u ^ 2) - Real.log v +
      2 * Real.log (Real.sqrt (v / b) / |u|) := by
    have hsq := Real.log_pow (Real.sqrt (v / b) / |u|) 2
    rw [div_pow, Real.sq_sqrt hvb.le, sq_abs,
      Real.log_div hvb.ne' (pow_ne_zero _ hu),
      Real.log_div hv.ne' hb.ne'] at hsq
    rw [Real.log_div one_ne_zero hb.ne', Real.log_one]
    push_cast at hsq
    linarith only [hsq]
  have hh := Real.log_le_sub_one_of_pos (div_pos ht hu')
  have hmul := mul_le_mul_of_nonneg_left hh (sq_nonneg |u|)
  have hr : |u| ^ 2 * (Real.sqrt (v / b) / |u| - 1) =
      Real.sqrt (v / b) * |u| - u ^ 2 := by
    rw [mul_sub, sq, mul_assoc, mul_div_cancel₀ _ hu'.ne', mul_one, ← sq, sq_abs, mul_comm]
  rw [hr, sq_abs] at hmul
  rw [hl]
  unfold phi
  linarith only [hmul]

lemma tangent_error {b v z : ℝ} (hb : 0 < b) (hv : 0 < v) (hz : 0 ≤ z) (hzb : z ≤ b) :
    2 * Real.sqrt (v / b) * z - 2 * v ≤ z / 2 := by
  let t := Real.sqrt (v / b)
  have ht : t ^ 2 * b = v := by
    rw [show t ^ 2 = v / b from Real.sq_sqrt (div_pos hv hb).le, div_mul_cancel₀ _ hb.ne']
  have hz' : t ^ 2 * z ≤ v := (mul_le_mul_of_nonneg_left hzb (sq_nonneg t)).trans_eq ht
  change 2 * t * z - 2 * v ≤ z / 2
  linarith only [hz', mul_nonneg (sq_nonneg (2 * t - 1)) hz]

omit [DecidableEq I] in
/-- The entropy lower bound uses only the first moment of the absolute value.
The tangent fixes the scale in advance so no logarithm of this moment is needed. -/
lemma ent_lower (hp : 0 < p) (hq : p < 1) {b : ℝ} (hb : 0 < b)
    {f : (I → Bool) → ℝ} (hf : L1 p f ≤ b) (hv : 0 < energy p f) :
    energy p f * Real.log (1 / b) ≤ ent p f + L1 p f / 2 := by
  have h := avg_mono hp hq (fun x => log_tangent hb hv (f x))
  rw [avg_mul, avg_sub, avg_add, avg_sub, avg_mul, mul_avg, mul_avg] at h
  have herr := tangent_error hb hv (L1_nonneg hp hq f) hf
  unfold ent
  rw [show phi (energy p f) = energy p f * Real.log (energy p f) from rfl]
  unfold energy L1 at *
  linarith only [h, herr]

/-- Combined entropy bounds, including the case of vanishing second moment. -/
lemma log_bound (hp : 0 < p) (hq : p < 1) {b : ℝ} (hb : 0 < b)
    {f : (I → Bool) → ℝ} {s : Finset I} (h : Depends s f) (hf : L1 p f ≤ b) :
    energy p f * Real.log (1 / b) ≤
      (∑ j ∈ s, coeff p * energy p (D j f)) + L1 p f / 2 := by
  rcases (energy_nonneg hp hq f).eq_or_lt with hv | hv
  · rw [← hv, zero_mul]
    exact add_nonneg (sum_nonneg fun j _ => mul_nonneg (coeff_nonneg p) (energy_nonneg hp hq _))
      (div_nonneg (L1_nonneg hp hq f) (by norm_num))
  exact (ent_lower hp hq hb hf hv).trans (add_le_add (log_sobolev hp hq h) le_rfl)

/-! ## Recursive martingale estimate -/

/-- The two weights add up to one. For a difference taking values in
`{-1, 0, 1}`, both moments equal the probability of a nonzero difference. -/
def cost (p : ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  coeff p * energy p f + p * (1 - p) * (L1 p f / 2)

lemma cost_split (hp : 0 < p) (hq : p < 1) (i : I) (f : (I → Bool) → ℝ) :
    cost p (P p i f) + p * (1 - p) * (coeff p * energy p (D i f)) ≤ cost p f := by
  have h := mul_le_mul_of_nonneg_left (L1_P hp hq i f) (mul_nonneg hp.le (sub_pos.mpr hq).le)
  unfold cost
  rw [energy_split p i f]
  linarith only [h]

/-- The cost of the remaining differences absorbs the second differences
generated when applying the log-Sobolev estimate to `D i f`. -/
lemma cost_sum (hp : 0 < p) (hq : p < 1) {i : I} {s : Finset I}
    (hi : i ∉ s) (f : (I → Bool) → ℝ) :
    (∑ j ∈ s, cost p (D j (P p i f))) +
      p * (1 - p) * (∑ j ∈ s, coeff p * energy p (D j (D i f))) ≤
        ∑ j ∈ s, cost p (D j f) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rw [D_P hji, D_D hji]
  exact cost_split hp hq i _

/-- Each eliminated coordinate contributes an exact share of the variance.
The extra second-moment part of `cost` allows the multiplier `L` to exceed
`log (1 / b)` by up to `coeff p / (p * (1 - p))`. -/
lemma variance_bound (hp : 0 < p) (hq : p < 1) {b : ℝ} (hb : 0 < b)
    {L : ℝ} (hL : p * (1 - p) * L ≤ p * (1 - p) * Real.log (1 / b) + coeff p)
    {s : Finset I} {f : (I → Bool) → ℝ} (h : Depends s f)
    (hf : ∀ j ∈ s, L1 p (D j f) ≤ b) :
    (energy p f - avg p f ^ 2) * L ≤ ∑ j ∈ s, cost p (D j f) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨c, rfl⟩ := h.empty
    simp [energy, avg_const]
  | @insert i s hi ih =>
    have hP : ∀ j ∈ s, L1 p (D j (P p i f)) ≤ b := by
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [D_P hji]
      exact (L1_P hp hq i _).trans (hf j (mem_insert_of_mem hj))
    have hprev := ih (h.avgBit p) hP
    rw [avg_P] at hprev
    have hD := log_bound hp hq hb h.diff (hf i (mem_insert_self i s))
    have hstep := mul_le_mul_of_nonneg_left hD (mul_nonneg hp.le (sub_pos.mpr hq).le)
    have hcost := cost_sum hp hq hi f
    have hL' := mul_le_mul_of_nonneg_right hL (energy_nonneg hp hq (D i f))
    rw [sum_insert hi, energy_split p i f]
    rw [cost]
    linarith only [hprev, hstep, hcost, hL']

/-! ## Boolean specialization -/

/-- Indicator function of a Boolean event. -/
def asReal (f : (I → Bool) → Bool) (x : I → Bool) : ℝ := bit (f x)

omit [DecidableEq I] in
lemma energy_asReal (p : ℝ) (f : (I → Bool) → Bool) : energy p (asReal f) = prob p f := by
  unfold energy prob
  congr 1
  funext x
  unfold asReal
  cases f x <;> simp [bit]

lemma energy_D_asReal (p : ℝ) (f : (I → Bool) → Bool) (i : I) :
    energy p (D i (asReal f)) = influence p f i := by
  unfold energy influence
  congr 1
  funext x
  unfold D asReal
  cases f (update x i true) <;> cases f (update x i false) <;> norm_num [bit]

lemma cost_D_asReal (p : ℝ) (f : (I → Bool) → Bool) (i : I) :
    cost p (D i (asReal f)) = influence p f i := by
  rw [cost, energy_D_asReal, show L1 p (D i (asReal f)) = influence p f i from rfl]
  unfold coeff
  ring

/-- A bound for all multipliers up to `log (1 / b) + 1 / (p * (1 - p)) - 1 / 2`. -/
lemma boolean_bound (hp : 0 < p) (hq : p < 1) {b : ℝ} (hb : 0 < b)
    {L : ℝ} (hL : p * (1 - p) * L ≤ p * (1 - p) * Real.log (1 / b) + coeff p)
    {f : (I → Bool) → Bool} (hf : ∀ i, influence p f i ≤ b) :
    prob p f * (1 - prob p f) * L ≤ ∑ i, influence p f i := by
  have h : Depends univ (asReal f) := by
    intro x y he
    exact congrArg _ (funext fun i => he i (mem_univ i))
  have hbound := variance_bound hp hq hb hL h (fun j _ => hf j)
  simp only [energy_asReal, cost_D_asReal, show avg p (asReal f) = prob p f from rfl] at hbound
  rwa [show prob p f * (1 - prob p f) = prob p f - prob p f ^ 2 by ring]

end FS

/-- The influence inequality holds with the absolute constant one. -/
theorem influence_bound : InfluenceGoal := by
  refine ⟨1, one_pos, ?_⟩
  intro I _ _ p f b hp hq hb hf
  rw [one_mul]
  exact FS.boolean_bound hp hq hb (le_add_of_nonneg_right (FS.coeff_nonneg p)) hf

end Ramsey.Threshold
