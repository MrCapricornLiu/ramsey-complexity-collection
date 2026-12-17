module
public import Ramsey.Transversal.ReservoirGoal
public import Ramsey.Mass.Random

/-! # Random reservoirs on pairs of possibly overlapping lists

Restrict the bit matrix to a common set of 2K vertices and extend
the ordered-pair weights by zero. The larger grid accounts for the
diagonal and for both orientations of each edge in one application
of `Ramsey.Mass.weight_failure`.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.Transversal
open Mass
namespace ReservoirProof

variable {V : Type} [Fintype V] {K T : ℕ} {δ B : ℝ}

/-- The lists may overlap, but both factor through one larger list. -/
private theorem factor (hV : 2*K ≤ Fintype.card V) (u v : Fin K ↪ V) :
    ∃ (w : Fin (2*K) ↪ V) (l r : Fin K ↪ Fin (2*K)),
      (∀ i, w (l i) = u i) ∧ ∀ j, w (r j) = v j := by
  have hsize : #(univ.map u ∪ univ.map v) ≤ 2*K := by
    refine (card_union_le _ _).trans ?_
    simp [two_mul]
  obtain ⟨s, hs, _, hcard⟩ := exists_subsuperset_card_eq (subset_univ _) hsize
    (by rwa [card_univ])
  let e : Fin (2*K) ≃ s := (Fintype.equivFinOfCardEq (by rwa [Fintype.card_coe])).symm
  let w : Fin (2*K) ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have lift (t : Fin K ↪ V) (ht : univ.map t ⊆ s) :
      ∃ a : Fin K ↪ Fin (2*K), ∀ i, w (a i) = t i := by
    let z : Fin K ↪ s := t.codRestrict (↑s) (fun i => ht (mem_map.mpr ⟨i, mem_univ i, rfl⟩))
    refine ⟨z.trans e.symm.toEmbedding, fun i => ?_⟩
    change (e (e.symm (z i))).val = t i
    rw [e.apply_symm_apply]
    rfl
  obtain ⟨l, hl⟩ := lift u (Subset.trans subset_union_left hs)
  obtain ⟨r, hr⟩ := lift v (Subset.trans subset_union_right hs)
  exact ⟨w, l, r, hl, hr⟩

/-- Extending the weights by zero along the embedding of ordered pairs
preserves sums and divides the average by four. -/
private theorem pad (hK : 1 ≤ K) (hB : 0 < B) (l r : Fin K ↪ Fin (2*K))
    (a : Fin K → Fin K → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ B) :
    ∃ b : Fin (2*K) → Fin (2*K) → ℝ, (∀ x y, 0 ≤ b x y ∧ b x y ≤ B) ∧
      ∀ f : Fin (2*K) → Fin (2*K) → ℝ, (𝔼 x, 𝔼 y, f x y * b x y) =
        (𝔼 i, 𝔼 j, f (l i) (r j) * a i j) / 4 := by
  let e := l.prodMap r
  let w := Function.extend e (Function.uncurry a) (fun _ => 0)
  have inside (p : Fin K × Fin K) : w (e p) = a p.1 p.2 :=
    e.injective.extend_apply _ _ _
  have outside (p) (hp : p ∉ Set.range e) : w p = 0 :=
    Function.extend_apply' _ _ _ hp
  have bound (p) : 0 ≤ w p ∧ w p ≤ B := by
    by_cases h : p ∈ Set.range e
    · obtain ⟨z, rfl⟩ := h
      rw [inside]
      exact ha _ _
    · rw [outside _ h]
      exact ⟨le_rfl, hB.le⟩
  refine ⟨fun x y => w (x, y), fun x y => bound (x, y), fun f => ?_⟩
  have hs : (∑ p : Fin K × Fin K, f (l p.1) (r p.2) * a p.1 p.2) =
      ∑ p, f p.1 p.2 * w p := by
    apply Fintype.sum_of_injective e e.injective
    · intro p hp
      rw [outside _ hp, mul_zero]
    · intro p
      rw [inside]
      rfl
  rw [← expect_product', univ_product_univ, ← expect_product', univ_product_univ,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hs]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have h : (0 : ℝ) < K := by exact_mod_cast hK
  field_simp
  ring

private theorem padded_failure (hK : 1 ≤ K) (hδ : 0 < δ) (hN : 16 ≤ δ*K)
    (c : Bool) (l r : Fin K ↪ Fin (2*K)) (hB : 0 < B)
    (a : Fin K → Fin K → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ B) :
    (𝔼 g : BitsGraph (Fin (2*K)), flag ((𝔼 i, 𝔼 j,
      (2 * flag (reservoir g c (l i) (r j)) - 1) * a i j) < -(δ/4 * B))) ≤
      Real.exp (-(δ^2 * (K:ℝ)^2 / 2048)) := by
  obtain ⟨b, hb, he⟩ := pad hK hB l r a ha
  have : NeZero (2*K) := ⟨by omega⟩
  have hn : 8 ≤ δ/4 * (Fintype.card (Fin (2*K)) : ℝ) := by
    rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hN]
  have h := weight_failure c b hB (by positivity) hn hb
  rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · apply congrArg (univ.expect)
    funext g
    rw [he]
    apply congrArg flag
    apply propext
    unfold reservoir
    constructor <;> intro ht <;> linarith only [ht]
  · congr 1
    ring

/-- A fixed pair and a fixed test. Pulling back all ordered bits preserves
both the XOR edge model and every possible equality across the two lists. -/
private theorem weight_bound (hK : 1 ≤ K) (hV : 2*K ≤ Fintype.card V)
    (hδ : 0 < δ) (hN : 16 ≤ δ*K) (c : Bool) (u v : Fin K ↪ V)
    (hB : 0 < B) (a : Fin K → Fin K → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ B) :
    (𝔼 g : BitsGraph V, flag ((𝔼 i, 𝔼 j,
      (2 * flag (reservoir g c (u i) (v j)) - 1) * a i j) < -(δ/4 * B))) ≤
      Real.exp (-(δ^2 * (K:ℝ)^2 / 2048)) := by
  obtain ⟨w, l, r, hl, hr⟩ := factor hV u v
  refine le_trans (le_of_eq ?_) (padded_failure hK hδ hN c l r hB a ha)
  rw [← expect_restrictGraph w w.injective]
  simp only [reservoir, edge, ← hl, ← hr, w.injective.ne_iff]

private theorem sequence_bound (hK : 1 ≤ K) (hV : 2*K ≤ Fintype.card V)
    (hT : 1 ≤ T) (hδ : 0 < δ) (hN : 16 ≤ δ*K) (c : Bool) (u v : Fin K ↪ V) :
    (𝔼 g : BitsGraph V, flag (¬Pseudo (fun i j => reservoir g c (u i) (v j)) δ T)) ≤
      (2:ℝ)^(2*K*T) * Real.exp (-(δ^2 * (K:ℝ)^2 / 2048)) := by
  let a := fun (s : Fin T → Rect (Fin K)) (i j : Fin K) => max (∑ t, rect (s t) i j) 0
  let bad := fun s (g : BitsGraph V) =>
    (𝔼 i, 𝔼 j, (2 * flag (reservoir g c (u i) (v j)) - 1) * a s i j) < -(δ/4 * T)
  have ha (s : Fin T → Rect (Fin K)) (i j : Fin K) : 0 ≤ a s i j ∧ a s i j ≤ T := by
    refine ⟨le_max_right _ _, max_le ?_ (Nat.cast_nonneg _)⟩
    calc
      _ ≤ ∑ _t : Fin T, (1 : ℝ) := by
        apply sum_le_sum
        intro t _
        unfold rect sign
        split_ifs <;> norm_num
      _ = _ := by simp
  calc
    _ ≤ Fintype.card (Fin T → Rect (Fin K)) * Real.exp (-(δ^2 * (K:ℝ)^2 / 2048)) := by
      apply flag_union_bound _ bad
      · intro g hg
        obtain ⟨s, hs⟩ := not_forall.mp hg
        exact ⟨s, lt_of_not_ge hs⟩
      · exact fun s => weight_bound hK hV hδ hN c u v (by exact_mod_cast hT) (a s) (ha s)
    _ = _ := by
      simp only [Rect, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_mul, two_mul]

end ReservoirProof

/-- A simultaneous estimate for both colors, all ordered pairs of
injective lists, and all T-tuples of signed rectangles. -/
theorem reservoir_bound : ReservoirGoal := by
  intro V _ K T δ hK hV hT hδ hN
  let A := Bool × (Fin K ↪ V) × (Fin K ↪ V)
  let bad := fun (a : A) (g : BitsGraph V) =>
    ¬Pseudo (fun i j => reservoir g a.1 (a.2.1 i) (a.2.2 j)) δ T
  have hcard : Fintype.card A ≤ 2 * (Fintype.card V)^(2*K) := by
    have he : Fintype.card (Fin K ↪ V) ≤ (Fintype.card V)^K := by
      have h : Fintype.card (Fin K ↪ V) ≤ Fintype.card (Fin K → V) :=
        Fintype.card_le_of_injective _ Function.Embedding.coe_injective
      simpa only [Fintype.card_fun, Fintype.card_fin] using h
    simp only [A, Fintype.card_prod, Fintype.card_bool, two_mul, pow_add]
    exact Nat.add_le_add (Nat.mul_le_mul he he) (Nat.mul_le_mul he he)
  calc
    _ ≤ Fintype.card A * ((2:ℝ)^(2*K*T) * Real.exp (-(δ^2 * (K:ℝ)^2 / 2048))) := by
      apply flag_union_bound _ bad
      · intro g hg
        obtain ⟨c, hc⟩ := not_forall.mp hg
        obtain ⟨u, hu⟩ := not_forall.mp hc
        obtain ⟨v, hv⟩ := not_forall.mp hu
        exact ⟨(c, u, v), hv⟩
      · exact fun a => ReservoirProof.sequence_bound hK hV hT hδ hN a.1 a.2.1 a.2.2
    _ ≤ _ := by
      unfold failure
      rw [mul_assoc (2 * (Fintype.card V:ℝ)^(2*K))]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end Ramsey.Transversal
