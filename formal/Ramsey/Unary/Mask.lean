module
public import Ramsey.Unary.Chance

@[expose] public section
/-! # Independent vertex sampling for the unary clique bound -/
noncomputable section
open Finset Function
open scoped Classical
namespace Ramsey.Unary

variable {V : Type} {w : ℕ}

/-- Blank slots allow us to encode the empty set even when the vertex type is empty. -/
private theorem encode_set {W : Finset V} (h : W.card ≤ w) :
    ∃ f : Fin w → Option V, listed f = W := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card W ≤ Fintype.card (Fin w) by simpa using h)
  let b := fun x : W => some x.val
  refine ⟨extend e b (fun _ => none), ?_⟩
  ext v
  simp only [listed, mem_eraseNone, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hex : ∃ y, e y = i
    · obtain ⟨y, rfl⟩ := hex
      rw [e.injective.extend_apply] at hi
      exact Option.some.inj hi ▸ y.property
    · rw [extend_apply' _ _ _ hex] at hi
      contradiction
  · intro hv
    exact ⟨e ⟨v, hv⟩, e.injective.extend_apply b (fun _ => none) _⟩

private theorem listed_card_le (f : Fin w → Option V) : (listed f).card ≤ w :=
  (card_eraseNone_le _).trans (card_image_le.trans (by simp))

variable [Fintype V]

private def bitMass (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

private def restricted (r : ℝ) (U : Finset V) (b : Bool) (x : V → Bool) : ℝ :=
  if ∀ v ∈ U, x v = b then ∏ v, bitMass r (x v) else 0

/-- Weight of the masks agreeing with one fixed bit throughout U. -/
private theorem restricted_sum (r : ℝ) (U : Finset V) (b : Bool) :
    ∑ x, restricted r U b x = bitMass r b ^ U.card := by
  let m (v : V) (a : Bool) := if v ∈ U ∧ a ≠ b then (0 : ℝ) else bitMass r a
  have hm (v : V) : ∑ a, m v a = if v ∈ U then bitMass r b else 1 := by
    rw [Fintype.sum_bool]
    by_cases hv : v ∈ U <;> cases b <;> simp [m, hv, bitMass]
  calc
    _ = ∑ x : V → Bool, ∏ v, m v (x v) := by
      refine sum_congr rfl fun x _ => ?_
      unfold restricted
      split
      · rename_i h
        apply prod_congr rfl
        intro v _
        exact (ite_eq_right (fun h' => h'.2 (h v h'.1))).symm
      · rename_i h
        push Not at h
        obtain ⟨v, hv, hne⟩ := h
        symm
        apply prod_eq_zero (mem_univ v)
        simp [m, hv, hne]
    _ = ∏ v, ∑ a, m v a := (Fintype.prod_sum (κ := fun _ : V => Bool) m).symm
    _ = _ := by
      simp only [hm]
      rw [prod_ite_mem univ U (fun _ => bitMass r b), univ_inter, prod_const]

/-- The union bound for a cover of the cube by constant-bit restrictions. -/
private theorem cover_bound {J : Type} [Fintype J] (S : J → Finset V) (b : J → Bool)
    (cover : ∀ x : V → Bool, ∃ j, ∀ v ∈ S j, x v = b j)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    1 ≤ ∑ j, bitMass r (b j) ^ (S j).card := by
  calc
    1 = ∑ x : V → Bool, restricted r ∅ true x := by rw [restricted_sum]; simp
    _ ≤ ∑ x : V → Bool, ∑ j, restricted r (S j) (b j) x := by
      refine sum_le_sum fun x _ => ?_
      have hn (j : J) (_ : j ∈ univ) : 0 ≤ restricted r (S j) (b j) x := by
        unfold restricted
        split
        · refine prod_nonneg fun v _ => ?_
          unfold bitMass
          split
          · exact hr
          · exact sub_nonneg.mpr hr1
        · exact le_rfl
      obtain ⟨j, hj⟩ := cover x
      refine le_trans ?_ (single_le_sum hn (mem_univ j))
      unfold restricted
      rw [ite_eq_left hj]
      simp
    _ = _ := by rw [sum_comm]; simp only [restricted_sum]

/-- Every mask retains a q-set from C or removes all D chosen witnesses
for some row and short list. The latter cost is independent of q. -/
theorem sample_bound {ι V : Type} [Fintype ι] [Fintype V] {R : V → V → Prop}
    {A : ι → V → Prop} {w q D : ℕ} {C : Finset (Finset V)}
    (many : Many R A w D)
    (hit : ∀ B : V → Prop, Extend R (filterRows A B) w →
      ∃ W ∈ C, W.card = q ∧ ∀ v ∈ W, B v)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    1 ≤ (C.card : ℝ) * r^q + loss (Fintype.card V) (Fintype.card ι) w ((1-r)^D) := by
  let J := ι × (Fin w → Option V)
  have witnesses (j : J) : ∃ U : Finset V, U.card = D ∧
      ∀ v ∈ U, A j.1 v ∧ ∀ u ∈ listed j.2, R v u := by
    obtain ⟨T, hT, hgood⟩ := many j.1 (listed j.2) (listed_card_le j.2)
    obtain ⟨U, hUT, hU⟩ := exists_subset_card_eq hT
    exact ⟨U, hU, fun v hv => hgood v (hUT hv)⟩
  choose U hU hgood using witnesses
  let K := C.filter fun W => W.card = q
  have hK (W : K) : W.val.card = q := (mem_filter.mp W.property).2
  let S : ↥K ⊕ J → Finset V := Sum.elim Subtype.val U
  let b : ↥K ⊕ J → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have cover (x : V → Bool) : ∃ j, ∀ v ∈ S j, x v = b j := by
    by_cases h : Extend R (filterRows A (fun v => x v = true)) w
    · obtain ⟨W, hW, hq, hx⟩ := hit _ h
      exact ⟨Sum.inl ⟨W, mem_filter.mpr ⟨hW, hq⟩⟩, hx⟩
    by_contra hn
    apply h
    intro i W hW
    obtain ⟨f, rfl⟩ := encode_set hW
    by_contra hfail
    apply hn
    refine ⟨Sum.inr (i, f), ?_⟩
    intro v hv
    obtain ⟨ha, hadj⟩ := hgood (i, f) v hv
    exact Bool.eq_false_iff.mpr fun htrue => hfail ⟨v, ⟨ha, htrue⟩, hadj⟩
  calc
    1 ≤ ∑ j, bitMass r (b j) ^ (S j).card := cover_bound S b cover hr hr1
    _ = (K.card : ℝ) * r^q + loss (Fintype.card V) (Fintype.card ι) w ((1-r)^D) := by
      rw [Fintype.sum_sum_type]
      change (∑ W : K, r ^ W.val.card) + (∑ j : J, (1-r) ^ (U j).card) = _
      simp only [hK, hU, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, J,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, loss]
    _ ≤ _ := by
      refine add_le_add_left ?_ _
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (pow_nonneg hr _)

end Ramsey.Unary
