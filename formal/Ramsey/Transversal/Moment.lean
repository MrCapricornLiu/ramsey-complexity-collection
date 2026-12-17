module
public import Ramsey.Transversal.AmbientGoal

/-! # First moment for oriented tests in a common ambient graph

Each position has its own list of n labels in the ambient graph. For
each subset, average over its label assignments. Assign weight two
to the power of the number of active tests if the selected vertices
are distinct and every test passes. Give all other assignments weight
zero. Summing over subsets gives a random variable with mean at most
2^k. Below the cap n·2^k, every solution satisfies the local load bounds
and therefore incurs the prescribed global load.
-/

@[expose] public section
noncomputable section
open Finset Function Real
open scoped Classical BigOperators
namespace Ramsey.Transversal
namespace MomentProof

variable {I V W : Type} [Fintype I] [Fintype V]
  {u : I → V ↪ W} {H : I → I → V → V → Prop} {s : Bool} {g : BitsGraph W} {a : ℝ}

/-- The directed bits indexed by E can be flipped independently.
The reverse of each tested pair lies outside E, so this changes
the corresponding XOR edge by exactly the chosen mask bit. -/
private theorem mask [DecidableEq I] (E : Finset (I × I)) (s : Bool)
    (hE : ∀ i j, (i,j) ∈ E → (j,i) ∉ E) :
    (𝔼 g : BitsGraph I, flag (∀ p : E, edge g p.val.1 p.val.2 = s)) =
      1 / (2:ℝ)^E.card := by
  let flip := fun (w : E → Bool) (g : BitsGraph I) i j =>
    if h : (i,j) ∈ E then xor (g i j) (w ⟨(i,j),h⟩) else g i j
  let event := fun (g : BitsGraph I) => flag (∀ p : E, edge g p.val.1 p.val.2 = s)
  have hflip (w : E → Bool) : (𝔼 g, event (flip w g)) = 𝔼 g, event g := by
    have h : Involutive (flip w) := by
      intro g
      funext i j
      by_cases hij : (i,j) ∈ E <;> simp [flip, hij]
    exact Fintype.expect_bijective _ h.bijective _ _ fun _ => rfl
  have hpoint (g : BitsGraph I) : (𝔼 w, event (flip w g)) = 1/(2:ℝ)^E.card := by
    let shift := fun (w : E → Bool) (p : E) => xor (edge g p.val.1 p.val.2) (w p)
    have h : Involutive shift := by
      intro w
      funext p
      simp [shift]
    let t : E → Bool := fun _ => s
    calc
      _ = 𝔼 w, flag (w = t) := by
        apply Fintype.expect_bijective shift h.bijective
        intro w
        unfold event
        apply congrArg flag
        rw [funext_iff]
        refine propext (forall_congr' fun p => ?_)
        obtain ⟨⟨i, j⟩, hij⟩ := p
        simp only [edge, shift, flip, t, dite_eq_left hij, dite_eq_right (hE i j hij)]
        rw [Bool.xor_right_comm]
      _ = _ := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        rw [Fintype.sum_eq_single t (fun w hw => by simp [flag, hw])]
        simp [flag]
  calc
    _ = 𝔼 w, 𝔼 g, event (flip w g) := by
      simp_rw [hflip]
      exact (Fintype.expect_const _).symm
    _ = 𝔼 g, 𝔼 w, event (flip w g) := expect_comm _ _ _
    _ = _ := by simp_rw [hpoint]; exact Fintype.expect_const _

private def tests (H : I → I → V → V → Prop) (S : Finset I) (y : S → V) : Finset (S × S) :=
  {p : S × S | H p.1 p.2 (y p.1) (y p.2)}

private def vertex (u : I → V ↪ W) {S : Finset I} (y : S → V) (i : S) : W :=
  u i (y i)

private def weight (u : I → V ↪ W) (H : I → I → V → V → Prop) (s : Bool) (g : BitsGraph W)
    (S : Finset I) (y : S → V) : ℝ :=
  (2:ℝ)^(tests H S y).card * flag (Injective (vertex u y) ∧
    ∀ p : tests H S y, edge g (vertex u y p.val.1) (vertex u y p.val.2) = s)

omit [Fintype I] [Fintype V] in
private theorem weight_nonneg (u : I → V ↪ W) (H : I → I → V → V → Prop) (s : Bool)
    (g : BitsGraph W) (S : Finset I) (y : S → V) : 0 ≤ weight u H s g S y := by
  unfold weight flag
  split <;> positivity

omit [Fintype I] [Fintype V] in
private theorem weight_mean [Fintype W] (u : I → V ↪ W) (ho : Oriented H) (s : Bool)
    (S : Finset I) (y : S → V) :
    (𝔼 g : BitsGraph W, weight u H s g S y) ≤ 1 := by
  by_cases hy : Injective (vertex u y)
  · let E := tests H S y
    have hE (i j : S) (h : (i,j) ∈ E) : (j,i) ∉ E := by
      intro h'
      exact (ho i j (y i) (y j) (mem_filter.mp h).2).2 (y j) (y i) (mem_filter.mp h').2
    have h : (𝔼 g : BitsGraph W, flag (∀ p : E,
        edge g (vertex u y p.val.1) (vertex u y p.val.2) = s)) = 1 / (2:ℝ)^E.card :=
      (expect_restrictGraph (vertex u y) hy
        (fun b => flag (∀ p : E, edge b p.val.1 p.val.2 = s))).trans
        (mask E s hE)
    simp only [weight, hy, true_and, ← mul_expect]
    rw [h]
    exact (mul_one_div_cancel (by positivity : (2:ℝ)^E.card ≠ 0)).le
  · simp [weight, flag, hy]

/-- Average over the labels of exactly the positions in the subset. -/
private def block (u : I → V ↪ W) (H : I → I → V → V → Prop) (s : Bool) (g : BitsGraph W)
    (S : Finset I) : ℝ :=
  𝔼 y : S → V, weight u H s g S y

private def total (u : I → V ↪ W) (H : I → I → V → V → Prop) (s : Bool) (g : BitsGraph W) : ℝ :=
  ∑ S : Finset I, block u H s g S

omit [Fintype I] in
private theorem block_nonneg (u : I → V ↪ W) (H : I → I → V → V → Prop) (s : Bool)
    (g : BitsGraph W) (S : Finset I) : 0 ≤ block u H s g S :=
  expect_nonneg fun _ _ => weight_nonneg _ _ _ _ _ _

private theorem total_mean [Fintype W] [Nonempty V] (u : I → V ↪ W) (ho : Oriented H) (s : Bool) :
    (𝔼 g, total u H s g) ≤ (2:ℝ)^Fintype.card I := by
  unfold total block
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _S : Finset I, (1:ℝ) := by
      refine sum_le_sum fun S _ => ?_
      rw [expect_comm]
      exact expect_le univ_nonempty fun y _ => weight_mean u ho s S y
    _ = _ := by simp

omit [Fintype I] [Fintype V] in
private theorem load_eq (H : I → I → V → V → Prop) (x : I → V) (S : Finset I) :
    load H x S = ((tests H S (fun i => x i)).card : ℝ) := by
  unfold load tests
  rw [← sum_boole, Fintype.sum_prod_type, ← sum_attach]
  refine sum_congr rfl fun i _ => ?_
  exact (sum_attach S (fun j => flag (H i j (x i) (x j)))).symm

omit [Fintype I] [Fintype V] in
/-- Every solution contributes its full exponential weight on each subset,
including the empty subset. -/
private theorem solution_weight (ho : Oriented H) {x : I → V}
    (hx : Solution (lifted u H g s) x) (S : Finset I) :
    weight u H s g S (fun i => x i) = (2:ℝ)^load H x S := by
  have hinj : Injective (fun i => u i (x i)) := by
    intro i j h
    by_contra hij
    exact hx i j hij ⟨hij, Or.inl h⟩
  have hhit (p : tests H S (fun i => x i)) :
      edge g (u p.val.1 (x p.val.1)) (u p.val.2 (x p.val.2)) = s := by
    obtain ⟨⟨i,j⟩, h⟩ := p
    have ht : H i j (x i) (x j) := (mem_filter.mp h).2
    have hne := (ho _ _ _ _ ht).1
    by_contra hfail
    exact hx _ _ hne ⟨hne, Or.inr ⟨Or.inl ht, hfail⟩⟩
  have h : Injective (vertex u (S := S) (fun i => x i)) := hinj.comp Subtype.val_injective
  rw [weight, flag, ite_eq_left ⟨h, hhit⟩, mul_one, load_eq, rpow_natCast]

private def cap (n k : ℕ) := (n:ℝ) * 2^k

private theorem scale {n : ℕ} (hn : 0 < (n:ℝ)) (k : ℕ) (t : ℝ) :
    (2:ℝ)^(t*bits n + k + bits n) = cap n k * (n:ℝ)^t := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have hb : (2:ℝ)^bits n = n := by
    have hl : 0 < log 2 := log_pos (by norm_num)
    rw [rpow_def_of_pos h2, bits, mul_div_cancel₀ _ hl.ne', exp_log hn]
  rw [rpow_add h2, rpow_add h2, mul_comm t, rpow_mul h2.le, hb, rpow_natCast]
  unfold cap
  ring

private theorem sum_lt [Nonempty V] {B : ℝ}
    (h : total u H s g < B) (S : Finset I) :
    (∑ y : S → V, weight u H s g S y) < B * (Fintype.card V:ℝ)^S.card := by
  have h₁ : block u H s g S < B :=
    (single_le_sum (f := block u H s g) (fun T _ => block_nonneg _ _ _ _ T) (mem_univ S)).trans_lt h
  rw [block, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_coe,
    Nat.cast_pow] at h₁
  exact (div_lt_iff₀ (by positivity)).mp h₁

private theorem affordable [Nonempty V] (ho : Oriented H)
    (h : total u H s g < cap (Fintype.card V) (Fintype.card I))
    {x : I → V} (hx : Solution (lifted u H g s) x) (S : Finset I) :
    load H x S ≤ S.card * bits (Fintype.card V) +
      Fintype.card I + bits (Fintype.card V) := by
  apply (rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  rw [← solution_weight ho hx, scale (by positivity), rpow_natCast]
  exact (single_le_sum (f := weight u H s g S) (fun y _ => weight_nonneg _ _ _ _ _ y)
    (mem_univ _)).trans (sum_lt h S).le

/-- At the full set of positions the subtype restriction is a bijection. -/
private theorem all_sum (u : I → V ↪ W) (H : I → I → V → V → Prop) (s : Bool) (g : BitsGraph W) :
    (∑ x : I → V, weight u H s g univ (fun i => x i)) =
      ∑ y : ↥(univ : Finset I) → V, weight u H s g univ y := by
  let e : (I → V) ≃ (↥(univ : Finset I) → V) :=
    { toFun := fun x i => x i
      invFun := fun y i => y ⟨i, mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The full-set contribution of every solution pays for a factor n^(a k)
beyond the common cap. -/
private theorem few [Nonempty V] (ho : Oriented H) (ha : Expensive H a)
    (h : total u H s g < cap (Fintype.card V) (Fintype.card I)) :
    (number (lifted u H g s):ℝ) < (Fintype.card V:ℝ)^((1-a)*(Fintype.card I:ℝ)) := by
  let n := Fintype.card V
  let k := Fintype.card I
  let base := cap n k * (n:ℝ)^(a*k)
  let A : Finset (I → V) := {x | Solution (lifted u H g s) x}
  have hn : (0:ℝ) < n := by unfold n; positivity
  have hw : 0 ≤ base := by unfold base cap; positivity
  have point (x : I → V) (hx : x ∈ A) : base ≤ weight u H s g univ (fun i => x i) := by
    have hs : Solution (lifted u H g s) x := (mem_filter.mp hx).2
    rw [solution_weight ho hs]
    unfold base
    rw [← scale hn]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (ha x (affordable ho h hs)).le
  apply lt_of_mul_lt_mul_right _ hw
  calc
    _ = ∑ _x ∈ A, base := by rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ ∑ x ∈ A, weight u H s g univ (fun i => x i) :=
      sum_le_sum point
    _ ≤ ∑ x : I → V, weight u H s g univ (fun i => x i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => weight_nonneg _ _ _ _ _ _
    _ < cap n k * (n:ℝ)^k := by
      rw [all_sum]
      simpa only [card_univ] using sum_lt h univ
    _ = _ := by
      change cap n k * (n:ℝ)^k = (n:ℝ)^((1-a)*k) * (cap n k * (n:ℝ)^(a*k))
      rw [mul_left_comm _ (cap n k), ← rpow_add hn, show (1-a)*(k:ℝ)+a*k = k by ring,
        rpow_natCast]

end MomentProof

open MomentProof

/-- A single application of Markov's inequality controls all subset loads
and the number of complete solutions at the same time. -/
theorem ambient_moment : AmbientMomentGoal := by
  intro I V W _ _ _ u s a H hV ho ha
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card V)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^Fintype.card I)
  rw [one_mul, mul_assoc, expect_mul]
  refine le_trans (expect_le_expect fun g _ => ?_) (total_mean u ho s)
  unfold flag
  split
  · rename_i h
    rw [one_mul]
    exact le_of_not_gt fun ht => h (few ho ha ht)
  · rw [zero_mul]
    exact sum_nonneg fun S _ => block_nonneg u H s g S

/-- The original estimate uses the identity list at every position. -/
theorem moment : MomentGoal := by
  intro I V _ _ s a H hV ho ha
  exact ambient_moment (fun _ : I => Embedding.refl V) s a H hV ho ha

end Ramsey.Transversal
