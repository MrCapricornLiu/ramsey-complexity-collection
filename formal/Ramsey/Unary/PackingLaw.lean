module
public import Ramsey.Unary.Packing
public import Ramsey.Unary.RealGraph

/-! # Simultaneous estimates for disjoint external sets

For a fixed pool U and disjoint external sets W i, use one block of
entries for each (i,v) with v in U. The blocks can have different sizes,
including zero. We bound the negative exponential moment of the total
number of common neighbors counted with multiplicity across the sets.
-/
@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.Unary

variable {V Ω : Type} {a t w D : ℕ}

/-- Uniform averages over products of finite types factor. -/
private theorem product_mean {I : Type} [Fintype I] [DecidableEq I]
    {Y : I → Type} [∀ i, Fintype (Y i)] (f : ∀ i, Y i → ℝ) :
    (𝔼 y : (∀ i, Y i), ∏ i, f i (y i)) = ∏ i, 𝔼 u, f i u := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

variable [Fintype Ω] [Nonempty Ω]

/-- An injection into the coordinates of a uniform array gives independent
uniform blocks. The complement consists of all the unqueried entries. -/
private theorem block_mean {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {Y : I → Type} [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (e : (Σ i, Y i) → X) (he : Injective e)
    (f : ∀ i, (Y i → Ω) → ℝ) :
    (𝔼 g : X → Ω, ∏ i, f i (fun j => g (e ⟨i,j⟩))) =
      ∏ i, 𝔼 u, f i u := by
  let A := Set.range e
  let labels : (Σ i, Y i) ≃ A := Equiv.ofInjective _ he
  let rows : (A → Ω) ≃ (∀ i, Y i → Ω) :=
    (Equiv.arrowCongr labels.symm (Equiv.refl Ω)).trans (Equiv.piCurry (fun _ _ => Ω))
  let cut : (X → Ω) ≃ (∀ i, Y i → Ω) × (↥(Aᶜ) → Ω) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => Ω)).trans
      (Equiv.prodCongr rows (Equiv.refl _))
  trans 𝔼 p : (∀ i, Y i → Ω) × (↥(Aᶜ) → Ω), ∏ i, f i (p.1 i)
  · exact Fintype.expect_equiv cut _ _ fun _ => rfl
  · rw [← univ_product_univ,expect_product]
    simp only [Fintype.expect_const]
    exact product_mean f

private theorem block_moment {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : Ω → Prop) (hw : Fintype.card Y ≤ w) :
    (𝔼 u : Y → Ω, Real.exp (-flag (∀ y, P (u y)))) ≤
      Real.exp (-(rate P ^ w / 2)) := by
  have hp : 0 ≤ rate P := by
    refine expect_nonneg fun _ _ => ?_
    unfold flag
    split <;> norm_num
  have hp1 : rate P ≤ 1 := by
    refine expect_le univ_nonempty fun _ _ => ?_
    unfold flag
    split <;> norm_num
  have mass : (𝔼 u : Y → Ω, flag (∀ y, P (u y))) = rate P ^ Fintype.card Y := by
    have h (u : Y → Ω) : flag (∀ y, P (u y)) = ∏ y, flag (P (u y)) := by
      simp only [flag,Fintype.prod_ite_zero,prod_const_one]
      split_ifs <;> rfl
    simp_rw [h]
    rw [product_mean (Y := fun _ : Y => Ω) (fun _ x => flag (P x)),prod_const,card_univ]
    rfl
  have hexp (q : Prop) : Real.exp (-flag q) = 1 - (1 - Real.exp (-1)) * flag q := by
    by_cases h : q <;> simp [flag,h]
  have hh : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
  simp_rw [hexp]
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect,mass]
  refine le_trans ?_ (Real.one_sub_le_exp_neg _)
  linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hp (Fintype.card Y)),
    pow_le_pow_of_le_one hp hp1 hw]

section Coordinates

variable [LinearOrder V]

/-- Coordinate of the entry for u in W i and v in U. -/
private def loc (U : Finset V) (W : Fin t → Finset V)
    (r : Σ j : Fin t × ↥U, ↥(W j.1)) : V × V :=
  (min r.1.2.val r.2.val,max r.1.2.val r.2.val)

private theorem loc_injective (U : Finset V) (W : Fin t → Finset V)
    (hu : ∀ i, Disjoint U (W i)) (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    Injective (loc U W) := by
  rintro ⟨⟨i,v⟩,u⟩ ⟨⟨j,x⟩,y⟩ h
  change (min v.val u.val,max v.val u.val) = (min x.val y.val,max x.val y.val) at h
  have hpair : (v.val = x.val ∧ u.val = y.val) ∨ (v.val = y.val ∧ u.val = x.val) := by
    rcases le_total v.val u.val with h₁|h₁ <;> rcases le_total x.val y.val with h₂|h₂ <;>
      simp only [min_eq_left,min_eq_right,max_eq_left,max_eq_right,h₁,h₂,Prod.mk.injEq] at h <;>
      tauto
  rcases hpair with ⟨hv,he⟩|⟨hv,_⟩
  · have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (hd i j hn) u.property (he ▸ y.property)
    subst j
    have hvx : v = x := Subtype.ext hv
    have huy : u = y := Subtype.ext he
    subst x y
    rfl
  · exact False.elim (disjoint_left.mp (hu j) v.property (hv ▸ y.property))

end Coordinates

variable [Fintype V] [LinearOrder V]

private theorem packing_moment (P : Ω → Prop) (U : Finset V) (W : Fin t → Finset V)
    (hw : ∀ i, (W i).card ≤ w) (hu : ∀ i, Disjoint U (W i))
    (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    (𝔼 g : V × V → Ω, Real.exp (-(∑ i, ((common (rand P g) U (W i)).card : ℝ)))) ≤
      Real.exp (-((t:ℝ) * U.card * rate P ^ w / 2)) := by
  let f (j : Fin t × ↥U) (u : ↥(W j.1) → Ω) := Real.exp (-flag (∀ y, P (u y)))
  have h (g : V × V → Ω) : Real.exp (-(∑ i, ((common (rand P g) U (W i)).card : ℝ))) =
      ∏ j, f j (fun y => g (loc U W ⟨j,y⟩)) := by
    unfold f
    rw [← Real.exp_sum,sum_neg_distrib,Fintype.sum_prod_type]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [common,← sum_boole,← sum_coe_sort]
    refine sum_congr rfl fun v _ => ?_
    have he : (∀ u ∈ W i, rand P g v.val u) ↔
        ∀ u : ↥(W i), P (g (loc U W ⟨(i,v),u⟩)) := by
      refine ⟨fun h u => (h _ u.property).2,fun h u hmem => ⟨?_,h ⟨u,hmem⟩⟩⟩
      exact fun he => disjoint_left.mp (hu i) v.property (he ▸ hmem)
    trans flag (∀ u ∈ W i, rand P g v.val u)
    · by_cases h : ∀ u ∈ W i, rand P g v.val u <;> simp [flag,h]
    exact congrArg flag (propext he)
  simp_rw [h]
  rw [block_mean _ (loc_injective U W hu hd) f]
  calc
    _ ≤ ∏ _j : Fin t × ↥U, Real.exp (-(rate P ^ w / 2)) :=
      prod_le_prod₀ (fun j _ => expect_nonneg fun u _ => (Real.exp_pos _).le)
        (fun j _ => block_moment (Y := ↥(W j.1)) P (by simpa using hw j.1))
    _ = _ := by
      rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
        ← Real.exp_nat_mul,Nat.cast_mul]
      congr 1
      ring

/-- Failure for a fixed packing forces a small total count, also when t = 0. -/
private theorem packing_tail (P : Ω → Prop) (U : Finset V) (W : Fin t → Finset V)
    (ha : U.card = a) (hw : ∀ i, (W i).card ≤ w) (hu : ∀ i, Disjoint U (W i))
    (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    (𝔼 g : V × V → Ω, flag (¬∃ i, D ≤ (common (rand P g) U (W i)).card)) ≤
      Real.exp ((t:ℝ) * ((D:ℝ) - (a:ℝ) * rate P ^ w / 2)) := by
  let N (g : V × V → Ω) (i : Fin t) := ((common (rand P g) U (W i)).card : ℝ)
  calc
    _ ≤ Real.exp ((t:ℝ) * D) * (𝔼 g, Real.exp (-(∑ i, N g i))) := by
      rw [mul_expect]
      refine expect_le_expect fun g _ => ?_
      rw [← Real.exp_add,flag]
      split
      · rename_i hbad
        rw [Real.one_le_exp_iff,← sub_eq_add_neg,sub_nonneg]
        calc
          _ ≤ ∑ _i : Fin t, (D:ℝ) := by
            refine sum_le_sum fun i _ => ?_
            have hh : (common (rand P g) U (W i)).card < D :=
              lt_of_not_ge fun hn => hbad ⟨i,hn⟩
            exact Nat.cast_le.mpr hh.le
          _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      · exact (Real.exp_pos _).le
    _ ≤ Real.exp ((t:ℝ) * D) * Real.exp (-((t:ℝ) * U.card * rate P ^ w / 2)) :=
      mul_le_mul_of_nonneg_left (packing_moment P U W hw hu hd) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,ha]; congr 1; ring

omit [Fintype V] [LinearOrder V] in
private theorem encode (U : Finset V) {n : ℕ} (h : U.card ≤ n) :
    ∃ f : Fin n → Option V, listed f = U := by
  let f (i : Fin n) := if hi : i.val < U.card then
    some (U.equivFin.symm ⟨i.val,hi⟩).val else none
  refine ⟨f,?_⟩
  ext v
  simp only [listed,mem_eraseNone,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    unfold f at hi
    split at hi
    · exact Option.some.inj hi ▸ (U.equivFin.symm _).property
    · contradiction
  · intro hv
    let i := U.equivFin ⟨v,hv⟩
    refine ⟨⟨i.val,i.isLt.trans_le h⟩,?_⟩
    simp only [f,dite_eq_left i.isLt,Fin.eta,i,Equiv.symm_apply_apply]

/-- The union runs over ordered lists with optional blank entries. Invalid
encodings have empty failure events. No independence across packings is used. -/
private theorem rand_packed (P : Ω → Prop) (a t w D : ℕ) :
    (𝔼 g : V × V → Ω, flag (¬ Packed (rand P g) a t w D)) ≤
      packingLoss (Fintype.card V) a t w D (rate P) := by
  let S := (Fin a → Option V) × (Fin t → Fin w → Option V)
  let U (q : S) := listed q.1
  let W (q : S) (i : Fin t) := listed (q.2 i)
  let valid (q : S) := (U q).card = a ∧ (∀ i, (W q i).card ≤ w) ∧
    (∀ i, Disjoint (U q) (W q i)) ∧ (∀ i j, i ≠ j → Disjoint (W q i) (W q j))
  let E (q : S) (g : V × V → Ω) := valid q ∧
    ¬∃ i, D ≤ (common (rand P g) (U q) (W q i)).card
  calc
    _ ≤ Fintype.card S * Real.exp ((t:ℝ) * ((D:ℝ) - (a:ℝ) * rate P ^ w / 2)) := by
      apply flag_union_bound _ E
      · intro g hbad
        by_contra hn
        apply hbad
        intro T ha L hw hu hd
        obtain ⟨f,rfl⟩ := encode T ha.le
        choose s hs using fun i => encode (L i) (hw i)
        have he : (fun i => listed (s i)) = L := funext hs
        subst L
        exact Classical.byContradiction fun h => hn ⟨(f,s),⟨ha,hw,hu,hd⟩,h⟩
      · intro q
        by_cases h : valid q
        · simpa only [E,h,true_and] using
            packing_tail (D := D) P (U q) (W q) h.1 h.2.1 h.2.2.1 h.2.2.2
        · apply expect_le univ_nonempty
          intro g _
          simp only [E,h,false_and,flag,ite_false]
          exact (Real.exp_pos _).le
    _ = _ := by
      simp only [S,packingLoss,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
        Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_add,pow_mul]

/-- Simultaneously over every pool and every disjoint packing of short external sets. -/
theorem packing_probability {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (a t w D : ℕ) :
    probability (V := V) p (fun R => ¬ Packed R a t w D) ≤
      packingLoss (Fintype.card V) a t w D p := by
  apply probability_le_of_finite hp hp1 _ (packingLoss (Fintype.card V) a t w D)
  · unfold packingLoss
    fun_prop
  · exact fun _ P => rand_packed (V := V) P a t w D

end Ramsey.Unary
