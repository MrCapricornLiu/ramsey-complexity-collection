module
public import Ramsey.Matching.Kernel

/-! # Signed walk moments by toggling the set of unmatched labels -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {X I : Type} [Fintype X] [Fintype I]

/-- The outstanding labels consist precisely of the ones used an odd number of times. -/
def toggle (U : Finset I) (u : I) : Finset I :=
  if u ∈ U then U.erase u else insert u U

def walsh (b : I → Bool) (U : Finset I) : ℝ := ∏ u ∈ U, spin (b u)

omit [Fintype I] in
theorem walsh_toggle (b : I → Bool) (U : Finset I) (u : I) :
    walsh b (toggle U u) = walsh b U * spin (b u) := by
  unfold walsh toggle
  split_ifs with hu
  · rw [← U.prod_erase_mul _ hu, mul_assoc]
    cases h : b u <;> norm_num [spin]
  · rw [prod_insert hu, mul_comm]

theorem walsh_mean {U : Finset I} (h : U.Nonempty) :
    (𝔼 b, walsh b U) = 0 := by
  obtain ⟨u,hu⟩ := h
  have hf (b : I → Bool) : walsh (bitFlip u b) U = -walsh b U := by
    unfold walsh
    rw [← U.prod_erase_mul _ hu, ← U.prod_erase_mul (fun i => spin (b i)) hu,
      flip_same, spin_flip, mul_neg]
    congr 2
    exact prod_congr rfl fun i hi => by rw [flip_ne u b (mem_erase.mp hi).1]
  have he := Fintype.expect_equiv (bitFlip u) (fun b => walsh (bitFlip u b) U)
    (fun b => walsh b U) (fun _ => rfl)
  simp_rw [hf] at he
  rw [expect_neg_distrib] at he
  linarith

omit [Fintype I] in
theorem toggle_card (U : Finset I) (u : I) : (toggle U u).card ≤ U.card + 1 := by
  unfold toggle
  split_ifs with h
  · rw [card_erase_of_mem h]; omega
  · rw [card_insert_of_notMem h]

omit [Fintype I] in
theorem toggle_estimate (U : Finset I) (u : I) {γ : ℝ} (hγ : 0 < γ) :
    γ * γ^(toggle U u).card ≤ (γ^2 + mark (u ∈ U)) * γ^U.card := by
  unfold toggle
  split_ifs with h
  · rw [mark_of h, ← pow_succ', card_erase_add_one h, add_mul, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  · rw [mark_not h, add_zero, card_insert_of_notMem h, pow_succ']
    exact le_of_eq (by ring)

theorem sum_mem_mark (U : Finset I) (a : I → ℝ) :
    ∑ u, a u * mark (u ∈ U) = ∑ u ∈ U, a u := by
  simp only [mark, mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter]

variable {π : X → ℝ} {B : X → I → X → ℝ} {θ γ ρ : ℝ}

/-- Repeating a currently unmatched label costs at most `#U * θ` in row mass.
The potential `γ^#U` balances a new label against a repeated one. -/
theorem Kernel.toggle_sum (h : Kernel π B θ) (x : X) (U : Finset I)
    (hγ : 0 < γ) (hρ : 2 * γ ≤ ρ) (hU : U.card * θ ≤ γ^2) :
    (∑ u, ∑ y, B x u y * γ^(toggle U u).card) ≤ ρ * γ^U.card := by
  let a (u : I) := ∑ y, B x u y
  have ha (u : I) : 0 ≤ a u := sum_nonneg fun y _ => h.nonneg x u y
  have h₁ : ∑ u, a u * mark (u ∈ U) ≤ γ^2 := by
    rw [sum_mem_mark]
    refine (sum_le_sum (s := U) fun u _ => h.label x u).trans ?_
    rwa [sum_const, nsmul_eq_mul]
  have h₂ : ∑ u, a u * (γ^2 + mark (u ∈ U)) ≤ γ * ρ := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul]
    have h₃ : ∑ u, a u ≤ 1 := h.row x
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₃ (sq_nonneg γ),
      mul_le_mul_of_nonneg_left hρ hγ.le]
  simp_rw [← sum_mul]
  apply le_of_mul_le_mul_left _ hγ
  rw [mul_sum]
  have h₄ (u : I) :
      γ * (a u * γ^(toggle U u).card) ≤ a u * (γ^2 + mark (u ∈ U)) * γ^U.card := by
    rw [mul_left_comm, mul_assoc (a u)]
    exact mul_le_mul_of_nonneg_left (toggle_estimate U u hγ) (ha u)
  refine (sum_le_sum fun u _ => h₄ u).trans ?_
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

def pairMoment (B : X → I → X → ℝ) (m l : ℕ) (x y z : X) (U : Finset I) : ℝ :=
  𝔼 b, walsh b U * walk B b m x z * walk B b l y z

theorem pairMoment_comm (m l : ℕ) (x y z : X) (U : Finset I) :
    pairMoment B m l x y z U = pairMoment B l m y x z U := by
  unfold pairMoment
  exact expect_congr rfl fun _ _ => by ring

theorem pairMoment_succ (m l : ℕ) (x y z : X) (U : Finset I) :
    pairMoment B (m+1) l x y z U =
      ∑ u, ∑ a, B x u a * pairMoment B m l a y z (toggle U u) := by
  unfold pairMoment
  simp_rw [walk_succ, mul_sum, sum_mul, expect_sum_comm, mul_expect, walsh_toggle]
  refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  ring

theorem pairMoment_zero (x y z : X) (U : Finset I) (hγ : 0 < γ) :
    pairMoment B 0 0 x y z U ≤ γ^U.card := by
  unfold pairMoment
  simp_rw [walk_zero, ← expect_mul]
  rcases U.eq_empty_or_nonempty with hU | hU
  · subst U
    by_cases hx : x = z <;> by_cases hy : y = z <;> simp [walsh, mark, hx, hy]
  · rw [walsh_mean hU, zero_mul, zero_mul]
    positivity

/-- The total length of the two walks and the outstanding labels can only
decrease in the one-step recursion. This lets us use a single cutoff `K`. -/
theorem Kernel.pair_bound (h : Kernel π B θ) (hθ : 0 ≤ θ)
    (hγ : 0 < γ) (hρ : 2 * γ ≤ ρ) {K : ℕ} (hK : K * θ ≤ γ^2)
    (N : ℕ) {m l : ℕ} (e : m + l = N) (x y z : X) (U : Finset I) (hU : U.card + N ≤ K) :
    pairMoment B m l x y z U ≤ ρ^N * γ^U.card := by
  have hρ₀ : 0 ≤ ρ := le_trans (by positivity) hρ
  induction N generalizing m l x y U with
  | zero =>
    have : m = 0 := by omega
    have : l = 0 := by omega
    subst m l
    rw [pow_zero, one_mul]
    exact pairMoment_zero x y z U hγ
  | succ N ih =>
    have step (m l : ℕ) (e' : m + l = N) (x y : X) :
        pairMoment B (m+1) l x y z U ≤ ρ^(N+1) * γ^U.card := by
      rw [pairMoment_succ]
      have h₁ (u : I) (a : X) :
          B x u a * pairMoment B m l a y z (toggle U u) ≤
          ρ^N * (B x u a * γ^(toggle U u).card) := by
        rw [mul_left_comm (ρ^N)]
        exact mul_le_mul_of_nonneg_left (ih e' a y (toggle U u) (by
          have := toggle_card U u
          omega)) (h.nonneg _ _ _)
      refine (sum_le_sum fun u _ => sum_le_sum fun a _ => h₁ u a).trans ?_
      simp_rw [← mul_sum]
      rw [pow_succ, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine h.toggle_sum x U hγ hρ ((mul_le_mul_of_nonneg_right ?_ hθ).trans hK)
      exact_mod_cast (show U.card ≤ K by omega)
    cases m with
    | succ m => exact step m l (by omega) x y
    | zero =>
      cases l with
      | zero => omega
      | succ l =>
        rw [pairMoment_comm]
        exact step l 0 (by omega) y x

theorem Kernel.entry_second (h : Kernel π B θ) (hθ : 0 ≤ θ)
    (hγ : 0 < γ) (hρ : 2 * γ ≤ ρ) (k : ℕ) (hk : (↑(2*k) : ℝ) * θ ≤ γ^2)
    (x z : X) :
    (𝔼 b, walk B b k x z ^ 2) ≤ ρ^(2*k) := by
  have h₁ := h.pair_bound hθ hγ hρ hk (2*k) (m := k) (l := k)
    (by omega) x x z ∅ (by simp)
  simpa [pairMoment, walsh, pow_two] using h₁

/-- A single column controls all weights on the states simultaneously. -/
theorem Kernel.tail (h : Kernel π B θ) (hθ : 0 ≤ θ)
    (hγ : 0 < γ) (hρ : 2 * γ ≤ ρ) {p : ℕ} (hk : (↑(2*2^p : ℕ) : ℝ) * θ ≤ γ^2)
    {δ v : ℝ} (hδ : 0 ≤ δ) (hv : 0 < v) (hsize : Fintype.card X * v ≤ δ^(2^p)) :
    (𝔼 b, mark (Fails π B δ b)) ≤
      (Fintype.card X : ℝ)^2 * (ρ^(2*2^p) / v^2) := by
  let P (w : X × X) (b : I → Bool) := v < |walk B b (2^p) w.1 w.2|
  have hP (w : X × X) : (𝔼 b, mark (P w b)) ≤ ρ^(2*2^p) / v^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have he := even_markov (fun b => walk B b (2^p) w.1 w.2) 1 v hv.le
    exact he.trans (h.entry_second hθ hγ hρ _ hk w.1 w.2)
  have he := mark_union (Fails π B δ) P (fun b => h.witness b hδ hsize) hP
  simpa only [Fintype.card_prod, Nat.cast_mul, pow_two] using he

end Ramsey.Matching
