module
public import Ramsey.Matching.Kernel

/-! # Uniform bounded sampling via exchange of one coordinate -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {Z I : Type} [Fintype Z] [Fintype I]

theorem abs_avg (f : Z → ℝ) : |𝔼 z, f z| ≤ 𝔼 z, |f z| := by
  apply abs_le.mpr
  constructor
  · rw [← expect_neg_distrib]
    exact expect_le_expect fun _ _ => neg_abs_le _
  · exact expect_le_expect fun _ _ => le_abs_self _

theorem avg_bounded [Nonempty Z] {f : Z → ℝ} {c : ℝ} (hf : ∀ z, |f z| ≤ c) :
    |𝔼 z, f z| ≤ c := by
  refine (abs_avg f).trans ?_
  exact (expect_le_expect (s := univ) fun z _ => hf z).trans_eq (Fintype.expect_const c)

theorem power_diff {x y z : ℝ} (m : ℕ) (hz : |z| ≤ 1) (hxy : |x - y| ≤ 2) :
    z * (x^(2*m+1) - y^(2*m+1)) ≤ 2 * (2*(m:ℝ)+1) * (x^(2*m) + y^(2*m)) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hz).trans
    ((abs_pow_sub_pow_le x y (2*m+1)).trans ?_)
  rw [Nat.add_sub_cancel]
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_right hxy (by positivity))
    (max_even _ _ _) (by positivity) (by positivity)

variable [DecidableEq I]

theorem exchange (i : I) (G : (I → Z) → Z → ℝ) :
    (𝔼 x : I → Z, 𝔼 y, G (update x i y) (x i)) = 𝔼 x, 𝔼 y, G x y := by
  let swap : (I → Z) × Z → (I → Z) × Z := fun p => (update p.1 i p.2, p.1 i)
  have hswap : Involutive swap := by
    rintro ⟨x,y⟩
    simp [swap]
  have he := Fintype.expect_equiv hswap.toPerm
    (fun p : (I → Z) × Z => G (update p.1 i p.2) (p.1 i))
    (fun p => G p.1 p.2) (fun _ => rfl)
  simpa only [← univ_product_univ, expect_product] using he

def centered (f : Z → ℝ) (x : I → Z) : ℝ := ∑ i, (f (x i) - 𝔼 y, f y)

theorem centered_diff {f : Z → ℝ} (hf : ∀ z, |f z| ≤ 1) (i : I) (x : I → Z) (y : Z) :
    |centered f x - centered f (update x i y)| ≤ 2 := by
  unfold centered
  rw [← sum_sub_distrib, Fintype.sum_eq_single i]
  · rw [update_self, sub_sub_sub_cancel_right]
    exact (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans (by norm_num))
  · intro j hji
    rw [update_of_ne hji, sub_self]

variable [Nonempty Z]

theorem center_exchange (f : Z → ℝ) (i : I) (G : (I → Z) → ℝ) :
    (𝔼 x : I → Z, (f (x i) - 𝔼 y, f y) * G x) =
      𝔼 x : I → Z, 𝔼 y, f (x i) * (G x - G (update x i y)) := by
  have he := exchange i (fun x y => f y * G x)
  simp_rw [sub_mul, mul_sub, expect_sub_distrib, Fintype.expect_const]
  rw [he]
  simp_rw [← expect_mul]

theorem centered_term {f : Z → ℝ} (hf : ∀ z, |f z| ≤ 1) (i : I) (m : ℕ) :
    (𝔼 x : I → Z, (f (x i) - 𝔼 z, f z) * (centered f x)^(2*m+1)) ≤
      (8*((m:ℝ)+1)) * 𝔼 x : I → Z, (centered f x)^(2*m) := by
  rw [center_exchange]
  have he (x : I → Z) (y : Z) := power_diff m (hf (x i)) (centered_diff hf i x y)
  refine (expect_le_expect fun x _ => expect_le_expect fun y _ => he x y).trans ?_
  simp_rw [← mul_expect, expect_add_distrib, Fintype.expect_const]
  rw [← avg_update i (fun x : I → Z => (centered f x)^(2*m))]
  have hn : 0 ≤ 𝔼 x : I → Z, (centered f x)^(2*m) := expect_nonneg fun _ _ => even_nonneg _ _
  linarith

theorem centered_moment {f : Z → ℝ} (hf : ∀ z, |f z| ≤ 1) (m : ℕ) :
    (𝔼 x : I → Z, (centered f x)^(2*m)) ≤ (8*(m:ℝ)*Fintype.card I)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he (x : I → Z) : (centered f x)^(2*(m+1)) =
        ∑ i, (f (x i) - 𝔼 z, f z) * (centered f x)^(2*m+1) := by
      rw [← sum_mul, show 2*(m+1) = 2*m+1+1 by omega, pow_succ']
      rfl
    simp_rw [he]
    rw [expect_sum_comm]
    refine (sum_le_sum fun i _ => centered_term hf i m).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    push_cast
    rw [pow_succ']
    apply mul_le_mul
    · exact le_of_eq (by ring)
    · apply pow_le_pow_left₀ (by positivity)
      gcongr
      linarith
    · positivity
    · positivity

theorem sampling_moment [Nonempty I] {f : Z → ℝ} (hf : ∀ z, |f z| ≤ 1) (m : ℕ) :
    (𝔼 x : I → Z, ((𝔼 i, f (x i)) - 𝔼 z, f z)^(2*m)) ≤
      (8*(m:ℝ)/Fintype.card I)^m := by
  let N : ℝ := Fintype.card I
  have hn : 0 < N := by unfold N; positivity
  have hs (x : I → Z) : (𝔼 i, f (x i)) - (𝔼 z, f z) = centered f x / N := by
    rw [show (𝔼 z, f z) = (𝔼 _i : I, 𝔼 z, f z) from (Fintype.expect_const _).symm,
      ← expect_sub_distrib, Fintype.expect_eq_sum_div_card]
    rfl
  simp_rw [hs, div_pow, ← expect_div]
  refine (div_le_div_of_nonneg_right (centered_moment hf m) (by positivity)).trans ?_
  change (8*(m:ℝ)*N)^m / N^(2*m) ≤ (8*(m:ℝ))^m/N^m
  rw [mul_pow, pow_mul N 2 m, pow_two N, mul_pow N N m]
  exact le_of_eq (by field_simp)

variable {s n κ : ℕ}

theorem sample_tail (a : Scale s n κ) {f : Z → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    (𝔼 x : Fin (κ^400) → Z,
      mark (tiny κ 162 < |(𝔼 i, f (x i)) - 𝔼 z, f z|)) ≤ tiny κ (66*κ^6) := by
  have hk := a.kpos
  have : NeZero (κ^400) := ⟨(pow_pos hk _).ne'⟩
  apply le_of_mul_le_mul_right _ (pow_pos (a.tiny_pos 162) (2*κ^6))
  refine (even_markov (fun x : Fin (κ^400) → Z => (𝔼 i, f (x i)) - 𝔼 z, f z)
    _ _ (a.tiny_pos _).le).trans ((sampling_moment hf _).trans ?_)
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, tiny_pow, tiny_mul,
    show 66*κ^6 + 162*(2*κ^6) = 390*κ^6 by omega, ← tiny_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (pow_pos a.k0 _), tiny, one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos a.k0 _)]
  calc
    _ ≤ (κ:ℝ)^4 * (κ:ℝ)^6 * (κ:ℝ)^390 := by
      gcongr
      exact (show (8:ℝ) ≤ κ by linarith [a.k64]).trans (le_self_pow₀ a.k1 (by decide))
    _ = _ := by rw [← pow_add, ← pow_add]

theorem scale_dim (a : Scale s n κ) : 1 + 8192*s ≤ κ^4 := by
  have h : 8193 ≤ κ^3 := le_trans (by decide) (Nat.pow_le_pow_left a.large 3)
  have hh := Nat.mul_le_mul_right κ h
  rw [← pow_succ, show 3+1 = 4 by rfl] at hh
  have := a.large
  have := a.r_le
  omega

theorem scale_card (a : Scale s n κ) :
    (Fintype.card (Side s n) : ℝ) ≤ (κ:ℝ)^(8192*s) := by
  simp only [Side, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_mul]
  exact pow_le_pow_left₀ (by positivity) a.nhi _

theorem samples_exist (a : Scale s n κ)
    (F : Side s n → Z → ℝ) (hF : ∀ x z, |F x z| ≤ 1) :
    ∃ t : Fin (κ^400) → Z, ∀ x, |(𝔼 i, F x (t i)) - 𝔼 z, F x z| ≤ tiny κ 162 := by
  by_contra! h
  let P (x : Side s n) (t : Fin (κ^400) → Z) :=
    tiny κ 162 < |(𝔼 i, F x (t i)) - 𝔼 z, F x z|
  have hu := mark_union (fun _ => True) P (fun t _ => h t)
    (fun x => sample_tail a (hF x))
  rw [show (𝔼 _t : Fin (κ^400) → Z, mark True) = 1 by simp] at hu
  have hd := (scale_dim a).trans (Nat.pow_le_pow_right a.kpos (show 4 ≤ 6 by decide))
  have hl : 1 ≤ tiny κ 1 := hu.trans (a.spend (scale_card a) (by omega))
  rw [tiny, pow_one, le_div_iff₀ a.k0] at hl
  linarith [a.k64]

end Ramsey.Matching
