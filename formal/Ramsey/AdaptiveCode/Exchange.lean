module
public import Ramsey.AdaptiveCode.CompressionGoal
public import Ramsey.Union

/-! # Double sampling with arbitrary parameter sets

The first sample may choose a witness from an infinite class. A second,
independent sample certifies many successes for that witness. Swapping the
two observations independently in each coordinate then permits a union
bound over just the patterns on the fixed pairs.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {Γ : Type 1} {ι Ω : Type} {Bad : Γ → ι → Ω → Prop} {P : ℕ}

/-- A swap mask acts by an involution on pairs of samples. -/
private def swapAt (s : ι → Bool) (p : (ι → Ω) × (ι → Ω)) : (ι → Ω) × (ι → Ω) :=
  (fun i => if s i then p.2 i else p.1 i, fun i => if s i then p.1 i else p.2 i)

private theorem swap_involutive (s : ι → Bool) :
    Function.Involutive (swapAt (Ω := Ω) s) := by
  intro p
  apply Prod.ext <;> funext i <;> cases h : s i <;> simp [swapAt, h]

variable [Fintype ι]

private def Joint (Bad : Γ → ι → Ω → Prop) (p : (ι → Ω) × (ι → Ω)) : Prop :=
  ∃ x, (∀ i, Bad x i (p.1 i)) ∧ Fintype.card ι ≤ 2 * #{i | ¬ Bad x i (p.2 i)}

/-- If fewer than half the coordinates succeed, twice the number of
failures is at least M + 1. This form also works for M = 0. -/
private theorem failure_count (E : ι → Prop) (A : Prop)
    (h : Fintype.card ι ≤ 2 * #{i | ¬ E i} → A) :
    (Fintype.card ι : ℝ) + 1 ≤
      ((Fintype.card ι : ℝ) + 1) * flag A + 2 * ∑ i, flag (E i) := by
  unfold flag
  rw [sum_boole]
  by_cases ha : A
  · rw [ite_eq_left ha, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right ha, mul_zero, zero_add]
    have hn := mt h ha
    have ht := card_filter_add_card_filter_not (s := univ) E
    rw [card_univ] at ht
    exact_mod_cast (show Fintype.card ι + 1 ≤ 2 * (univ.filter E).card by omega)

section SecondSample

variable [Fintype Ω] [Nonempty Ω]

private theorem marginal (i : ι) (f : Ω → ℝ) :
    (𝔼 b : ι → Ω, f (b i)) = 𝔼 u, f u := by
  trans 𝔼 p : Ω × ({j : ι // j ≠ i} → Ω), f p.1
  · exact Fintype.expect_equiv (Equiv.funSplitAt i Ω) _ _ fun _ => rfl
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

private theorem second_sample (h : ∀ x i, (𝔼 u : Ω, flag (Bad x i u)) ≤ 1/4)
    (a : ι → Ω) :
    flag (∃ x, ∀ i, Bad x i (a i)) ≤ 2 * 𝔼 b, flag (Joint Bad (a, b)) := by
  by_cases ha : ∃ x, ∀ i, Bad x i (a i)
  · rw [show flag (∃ x, ∀ i, Bad x i (a i)) = 1 from ite_eq_left ha]
    obtain ⟨x, hx⟩ := ha
    have hm : (𝔼 b : ι → Ω, ∑ i, flag (Bad x i (b i))) ≤
        (Fintype.card ι : ℝ) * (1/4) := by
      rw [expect_sum_comm]
      calc
        _ ≤ ∑ _i : ι, (1/4 : ℝ) := by
          apply sum_le_sum
          intro i _
          rw [marginal i (fun u => flag (Bad x i u))]
          exact h x i
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hj : (Fintype.card ι : ℝ) + 1 ≤ 𝔼 b : ι → Ω,
        (((Fintype.card ι : ℝ) + 1) * flag (Joint Bad (a, b)) +
          2 * ∑ i, flag (Bad x i (b i))) := by
      apply le_expect univ_nonempty
      intro b _
      exact failure_count (fun i => Bad x i (b i)) _ (fun hg => ⟨x, hx, hg⟩)
    rw [expect_add_distrib, ← mul_expect, ← mul_expect] at hj
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (Fintype.card ι : ℝ) + 1 by positivity)
    linarith only [hj, hm]
  · rw [show flag (∃ x, ∀ i, Bad x i (a i)) = 0 from ite_eq_right ha]
    exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => by unfold flag; split <;> norm_num)

end SecondSample

/-- The exact cost of prescribing the swap bits on a set of coordinates. -/
private theorem mask_mass (T : Finset ι) (w : T → Bool) :
    (𝔼 s : ι → Bool, flag ((fun i : T => s i) = w)) = (1/2 : ℝ)^T.card := by
  trans 𝔼 p : (T → Bool) × ({j : ι // j ∉ T} → Bool), flag (p.1 = w)
  · exact Fintype.expect_equiv (Equiv.piEquivPiSubtypeProd (· ∈ T) (fun _ => Bool))
      _ _ fun _ => rfl
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [Fintype.sum_eq_single w (fun t ht => by simp [flag, ht])]
  simp [flag, one_div, inv_pow]

private def forced (w : ι → Bool × Bool) := univ.filter fun i => (w i).1 ≠ (w i).2

/-- On every disagreement, the bad observation must end up first. -/
private def Fits (w : ι → Bool × Bool) (s : ι → Bool) : Prop :=
  Fintype.card ι / 2 ≤ (forced w).card ∧
    (fun i : forced w => s i) = (fun i : forced w => (w i).2)

private theorem fits_mass (w : ι → Bool × Bool) :
    (𝔼 s, flag (Fits w s)) ≤ (1/2 : ℝ)^(Fintype.card ι / 2) := by
  by_cases h : Fintype.card ι / 2 ≤ (forced w).card
  · simp only [Fits, h, true_and]
    rw [mask_mass (forced w) (fun i : forced w => (w i).2)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  · simp only [Fits, h, false_and, flag, ite_false, expect_const_zero]
    positivity

private theorem fits_of_swapped (D : ι → Ω → Prop) (p : (ι → Ω) × (ι → Ω))
    (s : ι → Bool) (hx : ∀ i, D i ((swapAt s p).1 i))
    (hg : Fintype.card ι ≤ 2 * #{i | ¬ D i ((swapAt s p).2 i)}) :
    Fits (fun i => (decide (D i (p.1 i)), decide (D i (p.2 i)))) s := by
  let w := fun i => (decide (D i (p.1 i)), decide (D i (p.2 i)))
  change Fits w s
  have hi (i : ι) : ((w i).1 ≠ (w i).2 → s i = (w i).2) ∧
      (¬ D i ((swapAt s p).2 i) → (w i).1 ≠ (w i).2) := by
    have hb := hx i
    cases hs : s i <;> simp [swapAt, hs] at hb <;> simp [w, swapAt, hs, hb]
  constructor
  · have half : Fintype.card ι / 2 ≤ #{i | ¬ D i ((swapAt s p).2 i)} := by omega
    apply half.trans
    apply card_le_card
    intro i h
    exact mem_filter.mpr ⟨mem_univ _, (hi i).2 (mem_filter.mp h).2⟩
  · funext i
    exact (hi i).1 (mem_filter.mp i.2).2

private theorem finset_union {α Δ : Type} [Fintype Δ] (C : Finset α) (hc : C.card ≤ P)
    {δ : ℝ} (hd : 0 ≤ δ) (E : Δ → Prop) (Q : α → Δ → Prop)
    (bound : ∀ w, (𝔼 s, flag (Q w s)) ≤ δ)
    (cover : ∀ s, E s → ∃ w ∈ C, Q w s) : (𝔼 s, flag (E s)) ≤ P * δ := by
  have h : ∀ s, E s → ∃ w : C, Q w s := by
    intro s hs
    obtain ⟨w, hw, hws⟩ := cover s hs
    exact ⟨⟨w, hw⟩, hws⟩
  refine (flag_union_bound E (fun w : C => Q w) h (fun w => bound w)).trans ?_
  rw [Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hd

private theorem fixed_pair (hP : PatternLimit Bad P) (p : (ι → Ω) × (ι → Ω)) :
    (𝔼 s, flag (Joint Bad (swapAt s p))) ≤ (P : ℝ) * (1/2 : ℝ)^(Fintype.card ι / 2) := by
  obtain ⟨C, hc, hall⟩ := hP p.1 p.2
  refine finset_union C hc (by positivity) (fun s => Joint Bad (swapAt s p)) Fits fits_mass ?_
  rintro s ⟨x, hx, hg⟩
  exact ⟨_, hall x, fits_of_swapped (Bad x) p s hx hg⟩

theorem exchange : ExchangeGoal := by
  intro Γ ι Ω _ _ _ Bad P hP h
  have hinv (s : ι → Bool) :
      (𝔼 p, flag (Joint Bad (swapAt s p))) = 𝔼 p, flag (Joint Bad p) :=
    Fintype.expect_bijective _ (swap_involutive s).bijective _ _ (fun _ => rfl)
  calc
    _ ≤ 𝔼 a, (2 * 𝔼 b, flag (Joint Bad (a, b))) :=
      expect_le_expect fun a _ => second_sample h a
    _ = 2 * 𝔼 p, flag (Joint Bad p) := by
      rw [← mul_expect, ← univ_product_univ, expect_product]
    _ = 2 * 𝔼 s : ι → Bool, 𝔼 p, flag (Joint Bad (swapAt s p)) := by
      simp_rw [hinv]
      rw [Fintype.expect_const]
    _ = 2 * 𝔼 p, 𝔼 s, flag (Joint Bad (swapAt s p)) := by rw [expect_comm]
    _ ≤ 2 * ((P : ℝ) * (1/2 : ℝ)^(Fintype.card ι / 2)) :=
      mul_le_mul_of_nonneg_left (expect_le univ_nonempty (fun p _ => fixed_pair hP p)) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

end Ramsey.AdaptiveCode
