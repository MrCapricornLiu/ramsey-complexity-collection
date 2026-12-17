module
public import Ramsey.Transversal.TotalGoal

/-! # Simultaneous rounding to injective lists

Minimize the sum of squared deviations on the L-element subsets of
the support. If there are k tests, a one-point exchange shows that
this minimum is at most Lk/2. Apply the estimate at each position
with one test for every possible opposite endpoint.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.Transversal
namespace RoundProof

variable {I V : Type} [Fintype I] [Fintype V] {L : ℕ} {u : ℝ}
  {p : V → ℝ} {f : I → V → ℝ} {B : Finset V}

private def pool (p : V → ℝ) : Finset V := {x | 0 < p x}

private def deviation (p : V → ℝ) (L : ℕ) (f : I → V → ℝ) (B : Finset V) (i : I) : ℝ :=
  (∑ x ∈ B, f i x) - L * av p (f i)

private def energy (p : V → ℝ) (L : ℕ) (f : I → V → ℝ) (B : Finset V) : ℝ :=
  ∑ i, (deviation p L f B i)^2

private def linear (p : V → ℝ) (L : ℕ) (f : I → V → ℝ) (B : Finset V) (x : V) : ℝ :=
  ∑ i, deviation p L f B i * f i x

omit [Fintype I] in
private theorem enough (hL : 1 ≤ L) (hp : Dist L p) : L ≤ (pool p).card := by
  have h : (0:ℝ) < L := by exact_mod_cast hL
  have hsum : (∑ x ∈ pool p, p x) = 1 := by
    refine (sum_subset (subset_univ _) ?_).trans hp.1
    intro x _ hx
    exact le_antisymm (le_of_not_gt fun hx' => hx (mem_filter.mpr ⟨mem_univ _, hx'⟩))
      (hp.2 x).1
  have hcard : (L:ℝ) ≤ (pool p).card := calc
    _ = (L:ℝ) * ∑ x ∈ pool p, p x := by rw [hsum, mul_one]
    _ ≤ ∑ _x ∈ pool p, (1:ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => (le_div_iff₀' h).mp (hp.2 x).2
    _ = _ := by simp
  exact_mod_cast hcard

private theorem energy_eq (p : V → ℝ) (L : ℕ) (f : I → V → ℝ) (B : Finset V) :
    energy p L f B = (∑ x ∈ B, linear p L f B x) - L * av p (linear p L f B) := by
  unfold linear energy
  rw [sum_comm, av_sum]
  simp_rw [av_mul, ← mul_sum]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold deviation
  ring

/-- Replacing a selected point by an unused support point perturbs
each deviation by at most one. -/
private theorem exchange (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    (hB : B ⊆ pool p) (hc : B.card = L)
    (hmin : ∀ T ∈ (pool p).powersetCard L, energy p L f B ≤ energy p L f T)
    {x y : V} (hx : x ∈ B) (hy : y ∉ B) (hpy : 0 < p y) :
    linear p L f B x ≤ linear p L f B y + (Fintype.card I:ℝ)/2 := by
  let T := insert y (B.erase x)
  have hy' : y ∉ B.erase x := fun h => hy (mem_of_mem_erase h)
  have hT : T ∈ (pool p).powersetCard L := by
    refine mem_powersetCard.mpr ⟨insert_subset (mem_filter.mpr ⟨mem_univ _, hpy⟩)
      ((erase_subset x B).trans hB), ?_⟩
    unfold T
    rw [card_insert_of_notMem hy', card_erase_add_one hx, hc]
  let d := deviation p L f B
  have point (i : I) : (deviation p L f T i)^2 ≤
      (d i)^2 - 2 * (d i * f i x) + 2 * (d i * f i y) + 1 := by
    have he : deviation p L f T i = d i - f i x + f i y := by
      unfold T d deviation
      rw [sum_insert hy', sum_erase_eq_sub hx]
      ring
    have h₁ : -1 ≤ f i x - f i y := by linarith only [(hf i x).1, (hf i y).2]
    have h₂ : f i x - f i y ≤ 1 := by linarith only [(hf i x).2, (hf i y).1]
    rw [he]
    nlinarith only [h₁, h₂]
  have hs := (hmin T hT).trans (sum_le_sum fun i _ => point i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hs
  unfold energy at hs
  unfold d at hs
  unfold linear
  linarith only [hs]

omit [Fintype I] in
/-- Center at the largest selected value. Inside B use the point-mass
cap. Outside B the exchange bound makes the shifted terms nonnegative. -/
private theorem compare (hL : 1 ≤ L) (hp : Dist L p) (hc : B.card = L)
    (g : V → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ B, ∀ y ∉ B, 0 < p y → g x ≤ g y + a) :
    (∑ x ∈ B, g x) - L * av p g ≤ L*a := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  obtain ⟨z, hz, hmax⟩ := B.exists_max_image g (card_pos.mp (hc.symm ▸ hL))
  have hs : (∑ x ∈ B, (g x - g z)) ≤ L * av p (fun x => g x - g z + a) := by
    unfold av
    rw [mul_sum]
    calc
      _ ≤ ∑ x ∈ B, (L:ℝ) * (p x * (g x - g z + a)) := by
        refine sum_le_sum fun x hx => ?_
        have hx' : (L:ℝ)*p x ≤ 1 := (le_div_iff₀' hl).mp (hp.2 x).2
        have h₁ := mul_le_mul_of_nonpos_right hx' (sub_nonpos.mpr (hmax x hx))
        rw [← mul_assoc]
        exact (one_mul _).symm.trans_le (h₁.trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) (mul_nonneg hl.le (hp.2 x).1)))
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ hy => ?_
        by_cases hpy : 0 < p y
        · exact mul_nonneg hl.le (mul_nonneg hpy.le (by linarith only [h z hz y hy hpy]))
        · rw [le_antisymm (not_lt.mp hpy) (hp.2 y).1, zero_mul, mul_zero]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc, av_add, av_sub, av_const hp, av_const hp] at hs
  linarith only [hs]

private def flat (L : ℕ) (B : Finset V) (x : V) : ℝ :=
  if x ∈ B then 1/(L:ℝ) else 0

private def Rounded (L : ℕ) (p q : V → ℝ) : Prop :=
  ∃ e : Fin L ↪ V, (∀ i, 0 < p (e i)) ∧ ∀ g : V → ℝ, av q g = 𝔼 i, g (e i)

omit [Fintype I] in
private theorem av_flat (L : ℕ) (B : Finset V) (g : V → ℝ) :
    av (flat L B) g = (∑ x ∈ B, g x) / L := by
  simp only [av, flat, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum, mul_one,
    div_eq_inv_mul]

omit [Fintype I] in
private theorem flat_dist (hL : 1 ≤ L) (hc : B.card = L) : Dist L (flat L B) := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  constructor
  · have h := av_flat L B (fun _ => 1)
    simpa [av, hc, hl.ne'] using h
  · intro x
    unfold flat
    split <;> constructor <;> first | exact le_rfl | positivity

omit [Fintype I] in
private theorem flat_rounded (hB : B ⊆ pool p) (hc : B.card = L) : Rounded L p (flat L B) := by
  let e : Fin L ≃ B := (Fintype.equivFinOfCardEq (by rwa [Fintype.card_coe])).symm
  let u : Fin L ↪ V := e.toEmbedding.trans (Embedding.subtype _)
  refine ⟨u, fun i => (mem_filter.mp (hB (e i).property)).2, fun g => ?_⟩
  rw [av_flat, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  exact ((e.sum_comp (fun x : B => g x)).trans (B.sum_attach g)).symm

/-- One uniform list works simultaneously for the whole family of tests. -/
private theorem one (hL : 1 ≤ L) (hu : 0 < u) (hk : (Fintype.card I:ℝ) ≤ L*u^2)
    (hp : Dist L p) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) :
    ∃ q, Dist L q ∧ Rounded L p q ∧ ∀ i, av q (f i) ≤ av p (f i) + u := by
  obtain ⟨B, hb, hmin⟩ := ((pool p).powersetCard L).exists_min_image (energy p L f)
    (powersetCard_nonempty.mpr (enough hL hp))
  obtain ⟨hB, hc⟩ := mem_powersetCard.mp hb
  have he : energy p L f B ≤ (L:ℝ) * ((Fintype.card I:ℝ)/2) := by
    rw [energy_eq]
    exact compare hL hp hc _ (by positivity) fun _ hx _ hy hpy =>
      exchange hf hB hc hmin hx hy hpy
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  refine ⟨flat L B, flat_dist hL hc, flat_rounded hB hc, fun i => ?_⟩
  have hd : deviation p L f B i ≤ L*u := by
    apply le_of_sq_le_sq _ (by positivity)
    have h₁ : (deviation p L f B i)^2 ≤ energy p L f B :=
      single_le_sum (f := fun j => (deviation p L f B j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    refine (h₁.trans he).trans ?_
    rw [mul_pow, sq (L:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hk, Nat.cast_nonneg (α:=ℝ) (Fintype.card I)])
      hl.le
  rw [av_flat, div_le_iff₀ hl]
  unfold deviation at hd
  linarith only [hd]

variable {D : I → I → V → V → Prop} {q t : I → V → ℝ}

omit [Fintype I] in
private theorem pair_swap (hs : ∀ i j x y, D i j x y ↔ D j i y x)
    (q : I → V → ℝ) (i j : I) :
    pair (D i j) (q i) (q j) = pair (D j i) (q j) (q i) := by
  unfold pair
  rw [av_flip]
  exact av_congr fun y => av_congr fun x => congrArg flag (propext (hs i j x y))

private def fee (S : Finset I) (u : ℝ) (i : I) : ℝ := if i ∈ S then u else 0

private def Bound (D : I → I → V → V → Prop) (t q : I → V → ℝ) (S : Finset I) (u : ℝ) :=
  ∀ i j, i ≠ j → pair (D i j) (q i) (q j) ≤ pair (D i j) (t i) (t j) + fee S u i + fee S u j

omit [Fintype I] in
private theorem advance {S : Finset I} {i : I} {r : V → ℝ}
    (hs : ∀ i j x y, D i j x y ↔ D j i y x) (hi : i ∉ S)
    (h : Bound D t q S u)
    (hr : ∀ j, pair (D i j) r (q j) ≤ pair (D i j) (q i) (q j) + u) :
    Bound D t (update q i r) (insert i S) u := by
  have forward (j : I) (hj : j ≠ i) :
      pair (D i j) r (q j) ≤ pair (D i j) (t i) (t j) + u + fee S u j := by
    have old := h i j hj.symm
    rw [fee, ite_eq_right hi] at old
    linarith only [old, hr j]
  intro j k hjk
  by_cases hj : j = i
  · subst j
    simpa only [update_self, update_of_ne hjk.symm, fee, mem_insert, hjk.symm,
      false_or, true_or, ite_true] using forward k hjk.symm
  by_cases hk : k = i
  · subst k
    rw [pair_swap hs (update q i r), pair_swap hs t]
    simp only [update_self, update_of_ne hj, fee, mem_insert, hj, false_or, true_or, ite_true]
    rw [add_right_comm]
    exact forward j hj
  · simpa only [update_of_ne hj, update_of_ne hk, fee, mem_insert, hj, hk, false_or] using h j k hjk

/-- Replace one distribution at a time, testing the current distribution
at the other end of every pair. -/
private theorem many (hL : 1 ≤ L) (hu : 0 < u) (hk : (Fintype.card I:ℝ) ≤ L*u^2)
    (hs : ∀ i j x y, D i j x y ↔ D j i y x) (ht : ∀ i, Dist L (t i)) (S : Finset I) :
    ∃ q : I → V → ℝ, (∀ i, Dist L (q i)) ∧ (∀ i ∈ S, Rounded L (t i) (q i)) ∧
      (∀ i ∉ S, q i = t i) ∧ Bound D t q S u := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨t, ht, by simp, fun _ _ => rfl, by simp [Bound, fee]⟩
  | @insert i S hi ih =>
    obtain ⟨q, hq, hdone, hrest, hbound⟩ := ih
    let f := fun j x => av (q j) (fun y => flag (D i j x y))
    have hf (j : I) (x : V) : 0 ≤ f j x ∧ f j x ≤ 1 := by
      refine ⟨sum_nonneg fun y _ => mul_nonneg ((hq j).2 y).1 (flag_box _).1, ?_⟩
      exact (av_mono (hq j) fun y => (flag_box (D i j x y)).2).trans_eq (av_const (hq j) 1)
    obtain ⟨r, hr, he, htest⟩ := one hL hu hk (hq i) hf
    refine ⟨update q i r, ?_, ?_, ?_, advance hs hi hbound htest⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rwa [update_self]
      · rw [update_of_ne hj]
        exact hq j
    · intro j hj
      by_cases hji : j = i
      · subst j
        rw [update_self, ← hrest i hi]
        exact he
      · rw [update_of_ne hji]
        exact hdone j ((mem_insert.mp hj).resolve_left hji)
    · intro j hj
      have hji : j ≠ i := fun h => hj (mem_insert.mpr (Or.inl h))
      rw [update_of_ne hji]
      exact hrest j (fun h => hj (mem_insert_of_mem h))

end RoundProof

open RoundProof

/-- Each endpoint contributes at most one rounding error. -/
theorem round_lists : RoundGoal := by
  intro I V _ _ L u D p hL hu hk hs hp
  obtain ⟨q, _, hdone, _, hbound⟩ := many hL hu hk hs hp univ
  choose e he ha using fun i => hdone i (mem_univ i)
  refine ⟨e, he, fun i j hij => ?_⟩
  have h := hbound i j hij
  have eq : pair (D i j) (q i) (q j) = density (fun x y => D i j (e i x) (e j y)) := by
    unfold pair density
    rw [ha i]
    simp_rw [ha j]
  rw [eq] at h
  simpa only [fee, mem_univ, ite_true, two_mul, add_assoc] using h

end Ramsey.Transversal
