module
public import Ramsey.Mass.Tail

@[expose] public section

/-! # Uniform rectangle tests for a random graph

The diagonal always fails the distinctness test. Both orientations of
an unordered pair have the same random sign, even for asymmetric tests.
We combine their coefficients before applying the independent-sign bound.
-/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

variable {V : Type} [Fintype V] [LinearOrder V]

private theorem sum_upper (f : V → V → ℝ) :
    (∑ x, ∑ y, f x y) =
      (∑ p : UpperPairs V, (f p.val.1 p.val.2 + f p.val.2 p.val.1)) + ∑ x, f x x := by
  have hu (a : V → V → ℝ) :
      (∑ p : UpperPairs V, a p.val.1 p.val.2) =
        ∑ x, ∑ y, if x < y then a x y else 0 := by
    let s := (univ : Finset (V × V)).filter (fun p => p.1 < p.2)
    have hs (p : V × V) : p ∈ s ↔ p.1 < p.2 := by simp [s]
    rw [← sum_subtype s hs (fun p => a p.1 p.2)]
    simp only [s, sum_filter, Fintype.sum_prod_type]
  have hd (x : V) : f x x = ∑ y, if x = y then f x y else 0 := by simp
  rw [sum_add_distrib, hu f, hu (fun x y => f y x),
    sum_comm (f := fun x y => if x < y then f y x else 0)]
  simp_rw [hd]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy x y with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

private theorem signed_mean (g : BitsGraph V) (c : Bool) (a : V → V → ℝ) :
    (𝔼 x, 𝔼 y, (2 * flag (x ≠ y ∧ edge g x y = c) - 1) * a x y) =
      ((∑ p : UpperPairs V, (2 * flag (upperEdges g p = c) - 1) *
        (a p.val.1 p.val.2 + a p.val.2 p.val.1)) - ∑ x, a x x) / (Fintype.card V : ℝ)^2 := by
  let f := fun x y => (2 * flag (x ≠ y ∧ edge g x y = c) - 1) * a x y
  have hd (x : V) : f x x = -a x x := by simp [f, flag]
  have hp (p : UpperPairs V) :
      f p.val.1 p.val.2 + f p.val.2 p.val.1 =
        (2 * flag (upperEdges g p = c) - 1) * (a p.val.1 p.val.2 + a p.val.2 p.val.1) := by
    obtain ⟨⟨x, y⟩, h⟩ := p
    change x < y at h
    have he : edge g y x = edge g x y := Bool.xor_comm _ _
    simp [f, upperEdges, h.ne, h.ne', he, mul_add]
  change (𝔼 x, 𝔼 y, f x y) = _
  rw [← expect_product', univ_product_univ, Fintype.expect_eq_sum_div_card,
    Fintype.card_prod, Nat.cast_mul, ← pow_two, Fintype.sum_prod_type, sum_upper]
  simp_rw [hp, hd, sum_neg_distrib, sub_eq_add_neg]

private theorem diagonal_flag {s d δ B N : ℝ} (hn : 0 < N) (hd : d ≤ δ/8 * B * N^2) :
    flag ((s - d) / N^2 < -(δ/4 * B)) ≤ flag (s < -(δ/8 * B * N^2)) := by
  rw [div_lt_iff₀ (by positivity)]
  unfold flag
  split_ifs <;> linarith

variable [Nonempty V]

/-- A fixed, possibly asymmetric, nonnegative test against one edge color. -/
theorem weight_failure (c : Bool) (a : V → V → ℝ) {B δ : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hN : 8 ≤ δ * (Fintype.card V : ℝ))
    (ha : ∀ x y, 0 ≤ a x y ∧ a x y ≤ B) :
    (𝔼 g : BitsGraph V, flag ((𝔼 x, 𝔼 y,
      (2 * flag (x ≠ y ∧ edge g x y = c) - 1) * a x y) < -(δ/4 * B))) ≤
      Real.exp (-(δ^2 * (Fintype.card V : ℝ)^2 / 512)) := by
  let N := (Fintype.card V : ℝ)
  let A := fun p : UpperPairs V => a p.val.1 p.val.2 + a p.val.2 p.val.1
  let bad := fun w : UpperPairs V → Bool =>
    (∑ p, (2 * flag (w p = c) - 1) * A p) < -(δ/8 * B * N^2)
  have hn : 0 < N := by unfold N; positivity
  have hd : (∑ x, a x x) ≤ δ/8 * B * N^2 := by
    calc
      _ ≤ ∑ _x : V, B := sum_le_sum fun x _ => (ha x x).2
      _ = N * B := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by
        change 8 ≤ δ * N at hN
        linarith only [mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ N * B)]
  have hA (p : UpperPairs V) : |A p| ≤ 2 * B := by
    unfold A
    rw [abs_of_nonneg (add_nonneg (ha _ _).1 (ha _ _).1), two_mul]
    exact add_le_add (ha _ _).2 (ha _ _).2
  have hc : (Fintype.card (UpperPairs V) : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    have h : Fintype.card (UpperPairs V) ≤ Fintype.card (V × V) := Fintype.card_subtype_le _
    rw [Fintype.card_prod, ← pow_two] at h
    exact_mod_cast h
  calc
    _ ≤ 𝔼 g, flag (bad (upperEdges g)) := by
      apply expect_le_expect
      intro g _
      rw [signed_mean]
      exact diagonal_flag hn hd
    _ = 𝔼 w, flag (bad w) := expect_upperEdges (fun w => flag (bad w))
    _ ≤ _ := sign_lower_tail c A hB hδ hc hA

/-- Simultaneous control of all sequences of T signed rectangles for one color. -/
theorem pseudo_failure (V : Type) [Fintype V] [LinearOrder V] [Nonempty V] (c : Bool)
    {δ : ℝ} {T : ℕ} (hT : 0 < T) (hδ : 0 < δ) (hN : 8 ≤ δ * (Fintype.card V : ℝ)) :
    (𝔼 g : BitsGraph V, flag (¬Pseudo (fun x y => x ≠ y ∧ edge g x y = c) δ T)) ≤
      (2 : ℝ)^(2 * Fintype.card V * T) * Real.exp (-(δ^2 * (Fintype.card V : ℝ)^2 / 512)) := by
  let a := fun (u : Fin T → Rect V) (x y : V) => max (∑ i, rect (u i) x y) 0
  let bad := fun u (g : BitsGraph V) =>
    (𝔼 x, 𝔼 y, (2 * flag (x ≠ y ∧ edge g x y = c) - 1) * a u x y) < -(δ/4 * T)
  have ha (u : Fin T → Rect V) (x y : V) : 0 ≤ a u x y ∧ a u x y ≤ T := by
    refine ⟨le_max_right _ _, max_le ?_ (Nat.cast_nonneg _)⟩
    calc
      _ ≤ ∑ _i : Fin T, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        unfold rect sign
        split_ifs <;> norm_num
      _ = _ := by simp
  calc
    _ ≤ Fintype.card (Fin T → Rect V) * Real.exp (-(δ^2 * (Fintype.card V : ℝ)^2 / 512)) := by
      apply flag_union_bound _ bad
      · intro g hg
        obtain ⟨u, hu⟩ := not_forall.mp hg
        exact ⟨u, lt_of_not_ge hu⟩
      · exact fun u => weight_failure c (a u) (by exact_mod_cast hT) hδ hN (ha u)
    _ = _ := by
      simp only [Rect, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_mul, two_mul]

end Ramsey.Mass
