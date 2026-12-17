module
public import Ramsey.Transversal.AmbientGoal
public import Ramsey.Mass.Random
public import Ramsey.Transversal.Patch

/-! # The induced cost of a random challenge

We test the indicator of each directed table against the same edge color.
For lists in an ambient graph, the test only uses the union of the two
lists. Restricting the graph to that union preserves both the edge law
and every collision between the lists.

Only nonempty tables incur a deviation term. Summing the two directions
bounds the challenge density even if the tables overlap, so the cost bound
works without using the orientation hypothesis.
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace CostProof

variable {I V W : Type} [Fintype V] {H : I → I → V → V → Prop}
  {s : Bool} {g : BitsGraph W} {l r : V ↪ W} {u : I → V ↪ W} {c ε : ℝ}

private def signed (l r : V ↪ W) (A : V → V → Prop) (g : BitsGraph W) (s : Bool) : ℝ :=
  𝔼 x, 𝔼 y, (2 * flag (reservoir g s (l x) (r y)) - 1) * flag (A x y)

/-- Mass of the table outside the reservoir, including collisions between the two lists. -/
private def loss (l r : V ↪ W) (A : V → V → Prop) (g : BitsGraph W) (s : Bool) : ℝ :=
  𝔼 x, 𝔼 y, flag (A x y ∧ ¬reservoir g s (l x) (r y))

private theorem loss_nonneg (A : V → V → Prop) : 0 ≤ loss l r A g s :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => (flag_box _).1

private theorem signed_eq (A : V → V → Prop) :
    signed l r A g s = density A - 2 * loss l r A g s := by
  unfold signed density loss
  rw [mul_expect, ← expect_sub_distrib]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect, ← expect_sub_distrib]
  refine expect_congr rfl fun y _ => ?_
  by_cases h : A x y <;> by_cases t : reservoir g s (l x) (r y) <;> norm_num [flag, h, t]

private theorem loss_le (A : V → V → Prop) (ht : -(ε/4) ≤ signed l r A g s) :
    loss l r A g s ≤ density A / 2 + if ∃ x y, A x y then ε/8 else 0 := by
  split
  · rw [signed_eq] at ht
    linarith
  next he =>
    have h (x y) : ¬A x y := fun hx => he ⟨x, y, hx⟩
    simp [loss, density, flag, h]

private theorem one_test [Nonempty V] (A : V → V → Prop) (s : Bool)
    (hε : 0 < ε) (hn : 8 ≤ ε * Fintype.card V) :
    (𝔼 g : BitsGraph V, flag (signed (.refl V) (.refl V) A g s < -(ε/4))) ≤
      exp (-(ε^2*(Fintype.card V:ℝ)^2/512)) := by
  let : LinearOrder V := (Fintype.equivFin V).linearOrder
  have h := Mass.weight_failure s (fun x y => flag (A x y)) zero_lt_one hε hn
    (fun x y => flag_box (A x y))
  rw [mul_one] at h
  exact h

private def padded (l r : V ↪ W) (A : V → V → Prop) (x y : W) : Prop :=
  ∃ i j, l i = x ∧ r j = y ∧ A i j

private theorem signed_sum [Nonempty V] (l r : V ↪ W) (A : V → V → Prop) :
    signed l r A g s * (Fintype.card V : ℝ)^2 =
      ∑ p : V × V, (2 * flag (reservoir g s (l p.1) (r p.2)) - 1) * flag (A p.1 p.2) := by
  rw [signed, ← expect_product', univ_product_univ, Fintype.expect_eq_sum_div_card,
    Fintype.card_prod, Nat.cast_mul, ← pow_two, div_mul_cancel₀ _ (by positivity)]

/-- Extending by zero along the embedding of ordered pairs preserves the sum. -/
private theorem padded_eq [Fintype W] [Nonempty V] [Nonempty W] (l r : V ↪ W)
    (A : V → V → Prop) (g : BitsGraph W) (s : Bool) :
    signed (.refl W) (.refl W) (padded l r A) g s * (Fintype.card W : ℝ)^2 =
      signed l r A g s * (Fintype.card V : ℝ)^2 := by
  rw [signed_sum, signed_sum]
  symm
  let e := l.prodMap r
  apply Fintype.sum_of_injective e e.injective
  · intro p hp
    have h : ¬padded l r A p.1 p.2 := by
      rintro ⟨i, j, hi, hj, _⟩
      exact hp ⟨(i,j), Prod.ext hi hj⟩
    simp [flag, h]
  · intro p
    have h : padded l r A (l p.1) (r p.2) ↔ A p.1 p.2 := by
      simp [padded, l.injective.eq_iff, r.injective.eq_iff]
    exact congrArg (fun b => (2 * flag (reservoir g s (l p.1) (r p.2)) - 1) * flag b)
      (propext h.symm)

private theorem flag_le {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · simp [flag, hp, h hp]
  · rw [flag, ite_eq_right hp]
    exact (flag_box Q).1

/-- For `m ≤ 2*n`, set `δ*m = ε*n/2`. This gives `δ*m^2 ≤ ε*n^2`, so a
failure on the two lists implies failure on the entire padded square. -/
private theorem small_test [Fintype W] [Nonempty V] (l r : V ↪ W)
    (A : V → V → Prop) (s : Bool) (hε : 0 < ε) (hn : 16 ≤ ε * Fintype.card V)
    (hW : Fintype.card W ≤ 2 * Fintype.card V) :
    (𝔼 g : BitsGraph W, flag (signed l r A g s < -(ε/4))) ≤
      exp (-(ε^2*(Fintype.card V:ℝ)^2/2048)) := by
  have : Nonempty W := Nonempty.map l inferInstance
  let n := (Fintype.card V : ℝ)
  let m := (Fintype.card W : ℝ)
  let δ := ε*n/2/m
  have hn' : 0 < n := by unfold n; positivity
  have hm : 0 < m := by unfold m; positivity
  have hmn : m ≤ 2*n := by unfold m n; exact_mod_cast hW
  have hscale : δ*m = ε*n/2 := div_mul_cancel₀ _ hm.ne'
  have hmin : 8 ≤ δ*m := by
    rw [hscale]
    change 16 ≤ ε*n at hn
    linarith
  have hcomp : δ*m^2 ≤ ε*n^2 := by
    rw [sq m, ← mul_assoc, hscale]
    linarith only [mul_le_mul_of_nonneg_left hmn (by positivity : 0 ≤ ε*n/2)]
  have hp := one_test (padded l r A) s (by unfold δ; positivity : 0 < δ) hmin
  refine le_trans ?_ (hp.trans_eq ?_)
  · refine expect_le_expect fun g _ => flag_le fun ht => ?_
    apply (mul_lt_mul_iff_of_pos_right (pow_pos hm 2)).mp
    rw [padded_eq]
    change signed l r A g s * n^2 < -(δ/4) * m^2
    linarith only [mul_lt_mul_of_pos_right ht (pow_pos hn' 2), hcomp]
  · change exp (-(δ^2*m^2/512)) = exp (-(ε^2*n^2/2048))
    rw [← mul_pow, hscale]
    congr 1
    ring

/-- Restrict the random graph to the union, even for overlapping lists. -/
private theorem ambient_test [Fintype W] [Nonempty V] (l r : V ↪ W)
    (A : V → V → Prop) (s : Bool) (hε : 0 < ε) (hn : 16 ≤ ε * Fintype.card V) :
    (𝔼 g : BitsGraph W, flag (signed l r A g s < -(ε/4))) ≤
      exp (-(ε^2*(Fintype.card V:ℝ)^2/2048)) := by
  let T := univ.map l ∪ univ.map r
  let e : T ↪ W := Function.Embedding.subtype _
  let a : V ↪ T := l.codRestrict (↑T) fun x =>
    mem_union_left _ (mem_map.mpr ⟨x, mem_univ x, rfl⟩)
  let b : V ↪ T := r.codRestrict (↑T) fun y =>
    mem_union_right _ (mem_map.mpr ⟨y, mem_univ y, rfl⟩)
  have hT : Fintype.card T ≤ 2 * Fintype.card V := by
    rw [Fintype.card_coe]
    exact (card_union_le _ _).trans (by simp [two_mul])
  refine le_trans (le_of_eq ?_) (small_test a b A s hε hn hT)
  -- Match the equality instance used for the graph space in small_test.
  rw [← @expect_restrictGraph T W _ _ (fun x y => Classical.propDecidable (x = y)) _
    e e.injective]
  have hne (x y) : l x ≠ r y ↔ a x ≠ b y :=
    show e (a x) ≠ e (b y) ↔ a x ≠ b y from e.injective.ne_iff
  simp only [signed, reservoir, edge, hne]
  rfl

private theorem cover {P Q R : Prop} (h : P → Q ∨ R) : flag P ≤ flag Q + flag R := by
  by_cases hp : P
  · rcases h hp with hq | hr
    · simpa [flag, hp, hq] using (flag_box R).1
    · simpa [flag, hp, hr] using (flag_box Q).1
  · simpa [flag, hp] using add_nonneg (flag_box Q).1 (flag_box R).1

omit [Fintype V] in
private theorem lifted_le (u : I → V ↪ W) (H : I → I → V → V → Prop)
    (g : BitsGraph W) (s : Bool) (i j : I) (x y : V) :
    flag (lifted u H g s i j x y) ≤ flag (u i x = u j y) +
      (flag (H i j x y ∧ ¬reservoir g s (u i x) (u j y)) +
       flag (H j i y x ∧ ¬reservoir g s (u j y) (u i x))) := by
  refine le_trans (cover (fun h => h.2)) (add_le_add le_rfl (cover ?_))
  rintro ⟨h | h, he⟩
  · exact Or.inl ⟨h, fun ht => he ht.2⟩
  · have hsymm : edge g (u i x) (u j y) = edge g (u j y) (u i x) := Bool.xor_comm _ _
    exact Or.inr ⟨h, fun ht => he (hsymm.trans ht.2)⟩

/-- Injectivity of the second list leaves at most one collision per row. -/
private theorem collision [Nonempty V] (l r : V ↪ W) :
    (𝔼 x, 𝔼 y, flag (l x = r y)) ≤ 1 / (Fintype.card V : ℝ) := by
  refine expect_le univ_nonempty fun x _ => ?_
  simp only [Fintype.expect_eq_sum_div_card, flag, sum_boole]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  exact card_le_one.mpr fun a ha b hb =>
    r.injective ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

private theorem pair_le [Nonempty V] (u : I → V ↪ W) (H : I → I → V → V → Prop)
    (g : BitsGraph W) (s : Bool) (i j : I) :
    (if i = j then 0 else density (lifted u H g s i j)) ≤
      1 / (Fintype.card V : ℝ) +
        (loss (u i) (u j) (H i j) g s + loss (u j) (u i) (H j i) g s) := by
  split
  · exact add_nonneg (by positivity) (add_nonneg (loss_nonneg _) (loss_nonneg _))
  calc
    _ ≤ 𝔼 x, 𝔼 y, (flag (u i x = u j y) +
          (flag (H i j x y ∧ ¬reservoir g s (u i x) (u j y)) +
           flag (H j i y x ∧ ¬reservoir g s (u j y) (u i x)))) :=
      expect_le_expect fun x _ => expect_le_expect fun y _ => lifted_le u H g s i j x y
    _ ≤ _ := by
      simp only [expect_add_distrib, loss]
      rw [expect_comm _ _ (fun x y => flag (H j i y x ∧ ¬reservoir g s (u j y) (u i x)))]
      exact add_le_add (collision (u i) (u j)) le_rfl

variable [Fintype I]

/-- The error is at most `ε/8` for each of at most `2 * bits n` active tables. -/
private theorem row_le (ho : Outgoing H c ε) (hε : 0 < ε)
    (ht : ∀ i j, -(ε/4) ≤ signed (u i) (u j) (H i j) g s) (i : I) :
    (∑ j, loss (u i) (u j) (H i j) g s) ≤ (c - ε/4) * bits (Fintype.card V) := by
  have h := sum_le_sum (s := univ) fun j _ => loss_le (H i j) (ht i j)
  rw [sum_add_distrib, ← sum_div, ← sum_filter, sum_const, nsmul_eq_mul] at h
  have hcount := mul_le_mul_of_nonneg_right (ho i).2 (by positivity : 0 ≤ ε/8)
  linarith only [h, (ho i).1, hcount]

/-- On a subset S the two directional sums coincide after transposition.
Requiring distinct ambient vertices contributes at most `|S|^2 / n` in total. -/
private theorem induced [Nonempty V] (ho : Outgoing H c ε) (hε : 0 < ε)
    (hd : (Fintype.card I : ℝ) / Fintype.card V ≤ ε * bits (Fintype.card V) / 4)
    (ht : ∀ i j, -(ε/4) ≤ signed (u i) (u j) (H i j) g s) : Induced (lifted u H g s) c := by
  intro S
  let L := fun i j => loss (u i) (u j) (H i j) g s
  let m := bits (Fintype.card V)
  have hr (i : I) : (∑ j ∈ S, L i j) ≤ (c - ε/4) * m :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => loss_nonneg _)).trans (row_le ho hε ht i)
  have hs : (∑ i ∈ S, ∑ j ∈ S, L i j) ≤ S.card * ((c - ε/4) * m) := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := S) fun i _ => hr i
  have hdiag : (S.card : ℝ) / Fintype.card V ≤ ε*m/4 :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S)) (by positivity)).trans hd
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (1 / (Fintype.card V : ℝ) + (L i j + L j i)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => pair_le u H g s i j
    _ = S.card * ((S.card : ℝ) / Fintype.card V) + 2 * (∑ i ∈ S, ∑ j ∈ S, L i j) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div]
      rw [sum_comm (f := fun i j => L j i), two_mul]
    _ ≤ S.card * (ε*m/4) + 2 * (S.card * ((c - ε/4) * m)) :=
      add_le_add (mul_le_mul_of_nonneg_left hdiag (by positivity))
        (mul_le_mul_of_nonneg_left hs (by norm_num))
    _ ≤ _ := by
      have hpos : 0 ≤ ε*m/4 := le_trans (by positivity) hdiag
      change _ ≤ 2*c*m*S.card
      linarith only [mul_nonneg (Nat.cast_nonneg S.card) hpos]

private theorem failure_bound [Fintype W] [Nonempty V] (u : I → V ↪ W) (s : Bool)
    (ho : Outgoing H c ε) (hε : 0 < ε)
    (hd : (Fintype.card I : ℝ) / Fintype.card V ≤ ε * bits (Fintype.card V) / 4)
    {B : ℝ} (ht : ∀ i j, (𝔼 g : BitsGraph W,
      flag (signed (u i) (u j) (H i j) g s < -(ε/4))) ≤ B) :
    (𝔼 g : BitsGraph W, flag (¬ Induced (lifted u H g s) c)) ≤
      (Fintype.card I : ℝ)^2 * B := by
  let bad := fun (p : I × I) (g : BitsGraph W) =>
    signed (u p.1) (u p.2) (H p.1 p.2) g s < -(ε/4)
  calc
    _ ≤ Fintype.card (I × I) * B := by
      apply flag_union_bound _ bad
      · intro g hg
        by_contra h
        exact hg (induced ho hε hd (fun i j => le_of_not_gt (fun hf => h ⟨(i,j), hf⟩)))
      · exact fun p => ht p.1 p.2
    _ = _ := by rw [Fintype.card_prod, Nat.cast_mul, pow_two]

end CostProof

open CostProof in
theorem cost : CostGoal := by
  intro I V _ _ s c ε H hV hε hn hd _ ho
  have : Nonempty V := Fintype.card_pos_iff.mp (zero_lt_one.trans hV)
  exact failure_bound (fun _ => .refl V) s ho hε hd (fun i j => one_test (H i j) s hε hn)

open CostProof in
theorem ambient_cost : AmbientCostGoal := by
  intro I V W _ _ _ u s c ε H hV hε hn hd _ ho
  have : Nonempty V := Fintype.card_pos_iff.mp (zero_lt_one.trans hV)
  have hmin : 16 ≤ ε * Fintype.card V := le_trans (by norm_num) hn
  have h := failure_bound u s ho hε hd (fun i j => ambient_test (u i) (u j) (H i j) s hε hmin)
  refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (by positivity))
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

end Ramsey.Transversal
