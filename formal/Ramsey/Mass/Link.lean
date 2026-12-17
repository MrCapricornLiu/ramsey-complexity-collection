module
public import Ramsey.Mass.Avoid
public import Ramsey.Core.Minimum

@[expose] public section

/-! # From sparse requests to a fixed selector

Each input specifies a pair of labels at two positions. For a fixed
selector, forbid the pair in both orientations if the labels coincide or
have the wrong edge color. Repeated requests need only one copy.
-/

noncomputable section
open scoped Classical BigOperators
open Finset BinaryRamsey
namespace Ramsey.Mass

private theorem mask_mass {I V : Type} [Fintype I] [Fintype V]
    (D : I → I → V → V → Prop) (T : Finset (I × I × V × V))
    (ht : ∀ i j x y, D i j x y → (j,i,x,y) ∈ T) :
    (∑ j, ∑ i, 𝔼 x, 𝔼 y, flag (D i j x y)) ≤ T.card / (Fintype.card V : ℝ)^2 := by
  have he : (∑ t, flag (t ∈ T)) = T.card := by
    rw [← sum_subset (subset_univ T) (fun t _ ht => by simp [flag, ht])]
    exact (sum_congr rfl (g:=fun _ => (1:ℝ)) fun t ht => by simp [flag, ht]).trans (by simp)
  rw [← he, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, ← sum_div,
    div_div, sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => sum_le_sum fun x _ =>
    sum_le_sum fun y _ => ?_
  by_cases h : D i j x y
  · simp [flag, h, ht i j x y h]
  · simp [flag, h]
    split <;> norm_num

variable {m : ℕ} {g : RG m} {c : Bool} {R : Type} [Fintype R]

/-- Any assignment promised by avoidance respects every request on which
both labels match. The selector stays fixed at the prescribed color. -/
theorem Avoids.fill {a : ℝ} (h : Avoids g c a)
    (Q : Core.Requests (Positions m) (Vert m) R)
    (hn : 2 * (Fintype.card R : ℝ) / ((2 : ℝ)^m)^2 ≤ a) :
    ∃ f : Positions m → Vert m, ∀ r, f (Q.first r) = Q.left r → f (Q.second r) = Q.right r →
      Q.left r ≠ Q.right r ∧ edge g (Q.left r) (Q.right r) = c := by
  let S := univ.image fun r => (Q.second r, Q.first r, Q.left r, Q.right r)
  let T := univ.image fun r => (Q.first r, Q.second r, Q.right r, Q.left r)
  let D := fun i j x y => ¬(x ≠ y ∧ edge g x y = c) ∧
    ((j,i,x,y) ∈ S ∨ (i,j,y,x) ∈ S)
  have hs (i j x y) (hd : D i j x y) : D j i y x := by
    refine ⟨fun hy => hd.1 ⟨hy.1.symm, ?_⟩, hd.2.symm⟩
    rw [edge, Bool.xor_comm]
    exact hy.2
  have ht (i j x y) (hd : D i j x y) : (j,i,x,y) ∈ S ∪ T := by
    apply mem_union.mpr
    rcases hd.2 with h' | h'
    · exact Or.inl h'
    obtain ⟨r,hr,he⟩ := mem_image.mp h'
    exact Or.inr (mem_image.mpr ⟨r,hr,congrArg (fun z => (z.2.1,z.1,z.2.2.2,z.2.2.1)) he⟩)
  have hb : (S ∪ T).card ≤ 2 * Fintype.card R := by
    rw [two_mul]
    exact (card_union_le S T).trans (Nat.add_le_add
      (card_image_le.trans card_univ.le) (card_image_le.trans card_univ.le))
  have hd := mask_mass D (S ∪ T) ht
  rw [show Fintype.card (Vert m) = 2^m by simp [Vert], Nat.cast_pow, Nat.cast_ofNat] at hd
  obtain ⟨f,hf⟩ := h D hs (fun _ _ _ _ he => he.1)
    (hd.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hb) (sq_nonneg _)).trans hn))
  refine ⟨f,fun r hx hy => ?_⟩
  by_contra hbad
  apply hf _ _ (Q.ne r)
  rw [hx,hy]
  exact ⟨hbad,.inl (mem_image_of_mem _ (mem_univ r))⟩

/-- A small family of consequences of single inputs misses a point of
the subcube with the prescribed selector. -/
theorem Avoids.misses (h : Avoids g c ((m:ℝ)^2/2^31))
    (L : R → Set (Assignment m)) (hs : ∀ r, Parity.leaf (Positions m) g (L r))
    (hn : 2^32 * Fintype.card R ≤ m^2 * (2^m)^2) :
    ∃ a : Assignment m, a none = c ∧ ∀ r, a ∉ L r := by
  unfold Parity.leaf at hs
  choose i j hij x y hl using hs
  let Q : Core.Requests (Positions m) (Vert m) R := ⟨i,j,x,y,hij⟩
  have hb : 2 * (Fintype.card R : ℝ) / ((2 : ℝ)^m)^2 ≤ (m:ℝ)^2 / 2^31 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm _ ((2 : ℝ)^31), ← mul_assoc, ← pow_succ]
    exact_mod_cast hn
  obtain ⟨f,hf⟩ := h.fill Q hb
  let a : Assignment m := fun z => z.elim c (fun t => f t.1 t.2)
  refine ⟨a,rfl,fun r hr => ?_⟩
  have he := hl r a hr
  rw [booleanEval_ramseyInput] at he
  split at he
  next hm =>
    obtain ⟨hx,hy,hbad⟩ := hm
    obtain ⟨hne,hcol⟩ := hf r hx hy
    exact hbad.elim hne (fun h' => h' hcol)
  next => exact zero_ne_one he

end Ramsey.Mass
