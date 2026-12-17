module
public import Ramsey.Window.Weights
public import Ramsey.CodeBounds

/-!
# Encoding low-weight binary Reed–Muller words

For `2 * m` variables the estimate holds whenever `m ≥ 528`. All bounds
below use finite sums and natural numbers.

* A directional difference lowers the degree by one and at most doubles
  the Hamming weight. For any assignment of nonnegative integer weights
  to the cube, some direction has weighted error at most the original
  relative Hamming weight times the sum of the weights.
* Iterating this estimate `m - m / 16` times gives a predictor of degree
  at most `m / 16` with weighted error at most one sixteenth of the total.
* Starting with unit weights, multiply the weight at each mistake by
  sixteen. The sum of the weights at most doubles per round. After
  `2 * m + 1` rounds each input has a strict majority of correct predictions.
* The predictor list determines the word. The count follows from
  `Ramsey.finrank_rm_le` at degree `(2 * m) / 32`.

Division of natural numbers in these statements rounds down.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
namespace LightProof

open Channel (K)
open Parity (Point Func V coord V_mono bitMon_V coord_V mul_V)

/-! ## Arbitrary directional differences -/

variable {I : Type}

/-- Translation by a vector of the binary cube. -/
def shift (a x : Point I) : Point I := fun i => xor (a i) (x i)

lemma shift_comm (a x : Point I) : shift a x = shift x a :=
  funext fun i => Bool.xor_comm (a i) (x i)

lemma shift_inv (a : Point I) : Involutive (shift a) := by
  intro x
  funext i
  simp [shift]

/-- The directional difference in direction `a`. -/
def delta (a : Point I) : Func I →ₗ[K] Func I where
  toFun f x := f x - f (shift a x)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    funext x
    simp only [Pi.smul_apply, smul_sub, RingHom.id_apply]

lemma delta_apply (a : Point I) (f : Func I) (x : Point I) :
    delta a f x = f x - f (shift a x) := rfl

lemma delta_coord (a x : Point I) (i : I) :
    coord i x - coord i (shift a x) = coord i a := by
  have h : ∀ u v : Bool, (if v then (1 : K) else 0) -
      (if xor u v then 1 else 0) = (if u then 1 else 0) := by
    rintro (_ | _) (_ | _) <;> simp [CharTwo.neg_eq]
  exact h (a i) (x i)

lemma delta_mul_coord (a : Point I) (f : Func I) (i : I) :
    delta a (f * coord i) = delta a f * coord i + coord i a • (f - delta a f) := by
  funext x
  simp only [delta_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [← delta_coord a x i]
  ring

lemma delta_empty (a : Point I) : delta a (bitMon K ∅) = 0 := by
  funext x
  simp [delta_apply, bitMon]

lemma delta_monomial (a : Point I) {s : Finset I} {k : ℕ} (hs : s.card ≤ k + 1) :
    delta a (bitMon K s) ∈ V I k := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [delta_empty]
  | @insert i s hi ih =>
    have hs' : s.card ≤ k := by simpa [card_insert_of_notMem hi] using hs
    have hmul : bitMon K (insert i s) = bitMon K s * coord i := by
      funext x
      simp only [Pi.mul_apply, bitMon, prod_insert hi, coord, mul_comm]
    rw [hmul, delta_mul_coord]
    have hdeg : delta a (bitMon K s) * coord i ∈ V I k ∧ delta a (bitMon K s) ∈ V I k := by
      cases k with
      | zero =>
        have he : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs')
        simp [he, delta_empty]
      | succ k =>
        have h := ih hs'
        exact ⟨mul_V h (coord_V i), V_mono I (Nat.le_succ k) h⟩
    exact add_mem hdeg.1 (Submodule.smul_mem _ _ (Submodule.sub_mem _ (bitMon_V hs') hdeg.2))

/-- One difference lowers the degree by at least one. -/
lemma delta_degree (a : Point I) {f : Func I} {k : ℕ} (hf : f ∈ V I (k + 1)) :
    delta a f ∈ V I k := by
  have h : V I (k + 1) ≤ (V I k).comap (delta a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    exact delta_monomial a hs
  exact h hf

/-! ## Weighted approximation -/

variable [Fintype I] [DecidableEq I]

/-- Total weight of the inputs on which a predictor disagrees with the word. -/
def err (w : Point I → ℕ) (f g : Func I) : ℕ :=
  ∑ x, if g x = f x then 0 else w x

lemma err_self (w : Point I → ℕ) (f : Func I) : err w f f = 0 := by simp [err]

lemma err_triangle (w : Point I → ℕ) (f g h : Func I) :
    err w f h ≤ err w f g + err w g h := by
  unfold err
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split_ifs <;> simp_all

lemma wt_sum (f : Func I) :
    wt f = ∑ x, if f x = 0 then (0 : ℕ) else 1 := by
  have h : (∑ x, if f x ≠ 0 then (1 : ℕ) else 0) = wt f := by
    simp only [wt, sum_boole, Nat.cast_id]
  simpa only [ne_eq, ite_not] using h.symm

lemma wt_delta (a : Point I) (f : Func I) : wt (delta a f) ≤ 2 * wt f := by
  have hshift : (∑ x, if f (shift a x) = 0 then (0 : ℕ) else 1) = wt f := by
    rw [wt_sum]
    exact Fintype.sum_bijective _ (shift_inv a).bijective _ _ (fun _ => rfl)
  calc
    wt (delta a f) ≤
        (∑ x, if f x = 0 then (0 : ℕ) else 1) +
        (∑ x, if f (shift a x) = 0 then (0 : ℕ) else 1) := by
      rw [wt_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      by_cases hx : f x = 0 <;> by_cases ha : f (shift a x) = 0 <;>
        simp [delta_apply, hx, ha]
      by_cases he : f x - f (shift a x) = 0 <;> simp [he]
    _ = 2 * wt f := by rw [hshift, ← wt_sum, two_mul]

/-- Each fixed input sees exactly `wt f` errors as the direction varies. -/
lemma err_sum (w : Point I → ℕ) (f : Func I) :
    ∑ a : Point I, err w f (delta a f) = wt f * ∑ x, w x := by
  unfold err
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [wt_sum, sum_mul]
  apply Fintype.sum_bijective _ (shift_inv x).bijective
  intro a
  rw [delta_apply, shift_comm a x]
  by_cases h : f (shift x a) = 0 <;> simp [h]

/-- Averaging over all directions selects a good difference for any weights. -/
lemma choose_delta (w : Point I → ℕ) (f : Func I) :
    ∃ a, Fintype.card (Point I) * err w f (delta a f) ≤ wt f * ∑ x, w x := by
  have h : (∑ a, Fintype.card (Point I) * err w f (delta a f)) ≤
      ∑ _a : Point I, wt f * ∑ x, w x := by
    rw [← mul_sum, err_sum, sum_const, card_univ, smul_eq_mul]
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨a, ha⟩

/-- After `k` steps the degree drops by `k`. Successive errors form a
geometric sum because a difference has weight at most twice that of the word. -/
lemma approximate (w : Point I → ℕ) {r k : ℕ} {f : Func I} (hf : f ∈ V I (r + k)) :
    ∃ g ∈ V I r, Fintype.card (Point I) * err w f g ≤
      (2 ^ k - 1) * wt f * ∑ x, w x := by
  induction k generalizing f with
  | zero => exact ⟨f, hf, by simp [err_self]⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := choose_delta w f
    obtain ⟨g, hg, he⟩ := ih (delta_degree a hf)
    have hpow : 2 ^ (k + 1) - 1 = 1 + 2 * (2 ^ k - 1) := by
      rw [pow_succ]
      have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    refine ⟨g, hg, ?_⟩
    calc
      _ ≤ Fintype.card (Point I) * (err w f (delta a f) + err w (delta a f) g) :=
        Nat.mul_le_mul_left _ (err_triangle _ _ _ _)
      _ ≤ wt f * (∑ x, w x) + (2 ^ k - 1) * wt (delta a f) * ∑ x, w x := by
        rw [mul_add]
        exact Nat.add_le_add ha he
      _ ≤ wt f * (∑ x, w x) + (2 ^ k - 1) * (2 * wt f) * ∑ x, w x := by
        gcongr
        exact wt_delta a f
      _ = _ := by
        rw [hpow]
        ring

/-- Predictors of degree `r` that reduce the weighted error to one sixteenth. -/
def Predictable (r : ℕ) (f : Func I) : Prop :=
  ∀ w : Point I → ℕ, ∃ g : V I r, 16 * err w f g.val ≤ ∑ x, w x

lemma predictable_of_weight {r k : ℕ} {f : Func I} (hf : f ∈ V I (r + k))
    (hsmall : 16 * 2 ^ k * wt f ≤ Fintype.card (Point I)) : Predictable r f := by
  intro w
  obtain ⟨g, hg, he⟩ := approximate w hf
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Point I))
  change Fintype.card (Point I) * (16 * err w f g) ≤ _
  calc
    _ = 16 * (Fintype.card (Point I) * err w f g) := by ring
    _ ≤ 16 * ((2 ^ k - 1) * wt f * ∑ x, w x) := Nat.mul_le_mul_left _ he
    _ = 16 * (2 ^ k - 1) * wt f * ∑ x, w x := by ring
    _ ≤ 16 * 2 ^ k * wt f * ∑ x, w x := by
      gcongr
      exact Nat.sub_le _ _
    _ ≤ _ := Nat.mul_le_mul_right _ hsmall

/-! ## From weighted predictors to exact encoding -/

/-- Multiply the weight of a mistake by sixteen, leaving a success unchanged. -/
def charge (f g : Func I) (x : Point I) : ℕ := if g x = f x then 1 else 16

/-- Pointwise product of the charges for a list of predictors. -/
def penalty {r t : ℕ} (f : Func I) (a : Fin t → V I r) (x : Point I) : ℕ :=
  ∏ j, charge f (a j).val x

lemma charge_sum (f g : Func I) (w : Point I → ℕ) (he : 16 * err w f g ≤ ∑ x, w x) :
    ∑ x, w x * charge f g x ≤ 2 * ∑ x, w x := by
  have h : ∑ x, w x * charge f g x = (∑ x, w x) + 15 * err w f g := by
    rw [err, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold charge
    by_cases hx : g x = f x <;> simp [hx]
    omega
  omega

omit [Fintype I] [DecidableEq I] in
lemma penalty_cons {r t : ℕ} (f : Func I) (g : V I r) (a : Fin t → V I r) (x : Point I) :
    penalty f (Fin.cons g a : Fin (t + 1) → V I r) x = charge f g.val x * penalty f a x := by
  simp [penalty, Fin.prod_univ_succ]

/-- Each stage at most doubles the total weight. The estimates are
deterministic since the current weights can be chosen arbitrarily. -/
lemma boost {r : ℕ} {f : Func I} (hf : Predictable r f) (t : ℕ) (w : Point I → ℕ) :
    ∃ a : Fin t → V I r, ∑ x, w x * penalty f a x ≤ 2 ^ t * ∑ x, w x := by
  induction t generalizing w with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [penalty]
  | succ t ih =>
    obtain ⟨g, hg⟩ := hf w
    obtain ⟨a, ha⟩ := ih (fun x => w x * charge f g.val x)
    refine ⟨Fin.cons g a, ?_⟩
    simp only [penalty_cons, ← mul_assoc]
    apply ha.trans
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (charge_sum f g.val w hg)

/-- With more predictors than input coordinates, every point has a
strict majority of correct predictions. -/
lemma encode {r : ℕ} {f : Func I} (hf : Predictable r f) {t : ℕ} (ht : Fintype.card I < t) :
    ∃ a : Fin t → V I r, ∀ x, penalty f a x < 4 ^ t := by
  obtain ⟨a, ha⟩ := boost hf t (fun _ => 1)
  simp only [one_mul, sum_const, card_univ, smul_eq_mul, mul_one] at ha
  have hcard : Fintype.card (Point I) = 2 ^ Fintype.card I := by
    change Fintype.card (I → Bool) = _
    rw [Fintype.card_fun, Fintype.card_bool]
  rw [hcard] at ha
  refine ⟨a, fun x => ?_⟩
  have hx : penalty f a x ≤ ∑ y, penalty f a y :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
  apply (hx.trans ha).trans_lt
  rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) ht) (by positivity)

omit [Fintype I] [DecidableEq I] in
/-- At an input where two words differ, each predictor incurs a charge
of sixteen for at least one of the two words. -/
lemma unique {r t : ℕ} {f g : Func I} (a : Fin t → V I r)
    (hf : ∀ x, penalty f a x < 4 ^ t) (hg : ∀ x, penalty g a x < 4 ^ t) : f = g := by
  funext x
  by_contra h
  have hprod : 16 ^ t ≤ penalty f a x * penalty g a x := by
    unfold penalty
    rw [← prod_mul_distrib]
    calc
      16 ^ t = ∏ _j : Fin t, (16 : ℕ) := by simp
      _ ≤ _ := by
        apply prod_le_prod
        intro j _
        unfold charge
        split_ifs <;> simp_all
  have hlt := Nat.mul_lt_mul_of_lt_of_lt (hf x) (hg x)
  rw [← mul_pow, show (4 : ℕ) * 4 = 16 by norm_num] at hlt
  exact hlt.not_ge hprod

/-- Count the encodings, with no need to record the chosen directions. -/
lemma count_predictable {r t : ℕ} (ht : Fintype.card I < t) (A : Set (Func I))
    (hA : ∀ f ∈ A, Predictable r f) : A.ncard ≤ 2 ^ (finrank K (V I r) * t) := by
  choose E hE using fun f : A => encode (hA f.val f.property) ht
  have hi : Injective E := by
    intro f g h
    apply Subtype.ext
    exact unique (E g) (h ▸ hE f) (hE g)
  have h := Fintype.card_le_of_injective E hi
  rw [Set.ncard_def, Set.encard, ENat.card_eq_coe_fintype_card, ENat.toNat_natCast]
  apply h.trans
  rw [Fintype.card_fun, Fintype.card_fin, Module.card_eq_pow_finrank (K := K), ← pow_mul]
  exact le_of_eq (by rw [show Fintype.card K = 2 from ZMod.card 2])

/-! ## The parameter window -/

/-- On successive blocks of sixteen integers the polynomial bound grows by
a factor of at most `(9 / 8) ^ 3`, and the exponential bound doubles. -/
lemma room_aux {n : ℕ} (hn : 33 ≤ n) : 32 * (16 * (n + 1)) ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 8 * (16 * (n + 1 + 1)) ≤ 9 * (16 * (n + 1)) := by omega
    have hpow := Nat.pow_le_pow_left h 3
    rw [mul_pow 8, mul_pow 9] at hpow
    rw [pow_succ 2 n]
    omega

lemma budgets {m : ℕ} (hm : 528 ≤ m) :
    16 * (2 * m ^ 3 + 1) ≤ 2 ^ (m / 16) ∧
      8 * (2 * m + 1) ≤ 2 ^ (m / 16) := by
  have h : 32 * (m + 1) ^ 3 ≤ 2 ^ (m / 16) := by
    refine le_trans ?_ (room_aux (show 33 ≤ m / 16 by omega))
    exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 3)
  rw [show (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 by ring] at h
  omega

lemma light_predictable {m r : ℕ} (hc : Fintype.card I = 2 * m) (hr : r ≤ m)
    (hb : 16 * (2 * m ^ 3 + 1) ≤ 2 ^ (m / 16))
    {f : Func I} (hf : f ∈ light (rm (β := I) K r) (2 * W m + 2 ^ m)) :
    Predictable (Fintype.card I / 32) f := by
  rw [show Fintype.card I / 32 = m / 16 by omega]
  apply predictable_of_weight (k := m - m / 16)
  · rw [show m / 16 + (m - m / 16) = m by omega]
    exact V_mono I hr hf.1
  have hcard : Fintype.card (Point I) = 2 ^ (2 * m) := by
    change Fintype.card (I → Bool) = _
    rw [Fintype.card_fun, Fintype.card_bool, hc]
  calc
    _ ≤ 16 * 2 ^ (m - m / 16) * (2 * W m + 2 ^ m) := Nat.mul_le_mul_left _ hf.2
    _ = 16 * (2 * m ^ 3 + 1) * 2 ^ (m - m / 16 + m) := by
      rw [W, pow_add]
      ring
    _ ≤ 2 ^ (m / 16) * 2 ^ (m - m / 16 + m) := Nat.mul_le_mul_right _ hb
    _ = _ := by rw [hcard, ← pow_add, show m / 16 + (m - m / 16 + m) = 2 * m by omega]

omit [DecidableEq I] in
lemma length_bound {m : ℕ} (hc : Fintype.card I = 2 * m)
    (hb : 8 * (2 * m + 1) ≤ 2 ^ (m / 16)) :
    finrank K (V I (Fintype.card I / 32)) * (2 * m + 1) ≤ 2 ^ m / 8 := by
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mpr
  have hdim : finrank K (V I (Fintype.card I / 32)) ≤ 2 ^ (Fintype.card I / 4) :=
    finrank_rm_le I K
  rw [mul_assoc, mul_comm (2 * m + 1)]
  refine (Nat.mul_le_mul hdim hb).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Finite form of the weight estimate with an explicit lower threshold. -/
lemma sparse_at {m r : ℕ} (hm : 528 ≤ m)
    (hc : Fintype.card I = 2 * m) (hr : r ≤ m) :
    (light (rm (β := I) K r) (2 * W m + 2 ^ m)).ncard ≤ 2 ^ (2 ^ m / 8) := by
  obtain ⟨hb, ht⟩ := budgets hm
  refine (count_predictable (r := Fintype.card I / 32) (t := 2 * m + 1) (by omega)
    _ (fun _ hf => light_predictable hc hr hb hf)).trans ?_
  exact Nat.pow_le_pow_right (by norm_num) (length_bound hc ht)

end LightProof

/-- The number of words in the specified low-weight range is at most `2 ^ (2 ^ m / 8)`. -/
theorem sparse : LightGoal := by
  unfold LightGoal
  filter_upwards [Filter.eventually_ge_atTop 528] with m hm
  intro I _ _ hc r hr
  exact LightProof.sparse_at hm hc hr

end Ramsey.Window
