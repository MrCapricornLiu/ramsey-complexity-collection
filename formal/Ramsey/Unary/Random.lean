module
public import Ramsey.Unary.Chance

@[expose] public section
/-! # Common neighbors and cliques in a random graph

Each unordered pair reads one coordinate of a uniform array over Ω. The
sets of coordinates for different candidates outside W are disjoint,
even when the row lists overlap.
-/
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.Unary

variable {ι V Ω : Type} [Fintype Ω] [Nonempty Ω]

section Independence

variable {X I : Type} [Fintype X] [DecidableEq X]

/-- Exchange a set of coordinates between two independent arrays. -/
private theorem split_expect (D : X → Prop) (f h : (X → Ω) → ℝ)
    (hf : ∀ g g', (∀ x, D x → g x = g' x) → f g = f g')
    (hh : ∀ g g', (∀ x, ¬D x → g x = g' x) → h g = h g') :
    (𝔼 g, f g * h g) = (𝔼 g, f g) * (𝔼 g, h g) := by
  let swap (p : (X → Ω) × (X → Ω)) :=
    (fun x => if D x then p.2 x else p.1 x, fun x => if D x then p.1 x else p.2 x)
  have hi : Involutive swap := by
    intro p
    ext x <;> by_cases hx : D x <;> simp [swap,hx]
  rw [Fintype.expect_mul_expect, ← expect_product', univ_product_univ]
  calc
    _ = 𝔼 p : (X → Ω) × (X → Ω), f p.2 * h p.2 := by
      rw [← univ_product_univ, expect_product]
      exact (Fintype.expect_const (ι := X → Ω) (𝔼 g, f g * h g)).symm
    _ = _ := by
      apply Fintype.expect_bijective swap hi.bijective
      intro p
      exact congrArg₂ (· * ·) (hf _ _ fun x hx => by simp [swap,hx])
        (hh _ _ fun x hx => by simp [swap,hx])

private theorem disjoint_product (S : Finset I) (D : I → X → Prop)
    (f : I → (X → Ω) → ℝ)
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ x, D i x → D j x → i = j)
    (hl : ∀ i ∈ S, ∀ g h, (∀ x, D i x → g x = h x) → f i g = f i h) :
    (𝔼 g, ∏ i ∈ S, f i g) = ∏ i ∈ S, 𝔼 g, f i g := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hs := subset_insert i S
    simp_rw [prod_insert hi]
    rw [← ih (fun j hj k hk => hd j (hs hj) k (hs hk)) (fun j hj => hl j (hs hj))]
    apply split_expect (D i) (f i) (fun g => ∏ j ∈ S, f j g) (hl i (mem_insert_self _ _))
    intro g h he
    refine prod_congr rfl fun j hj => hl j (hs hj) g h ?_
    exact fun x hx => he x fun hy => hi ((hd j (hs hj) i (mem_insert_self _ _) x hx hy) ▸ hj)

private theorem entries_mass [Fintype I] (P : Ω → Prop) (e : I → X) (he : Injective e) :
    (𝔼 g : X → Ω, flag (∀ i, P (g (e i)))) = rate P ^ Fintype.card I := by
  let f (i : I) (g : X → Ω) := flag (P (g (e i)))
  have h (g : X → Ω) : flag (∀ i, P (g (e i))) = ∏ i, f i g := by
    simp only [f,flag,Fintype.prod_ite_zero,prod_const_one]
    split_ifs <;> rfl
  have hm (i : I) : (𝔼 g, f i g) = rate P := by
    trans 𝔼 p : Ω × ({x // x ≠ e i} → Ω), flag (P p.1)
    · exact Fintype.expect_equiv (Equiv.piSplitAt (e i) (fun _ => Ω)) _ _ fun _ => rfl
    · rw [← univ_product_univ,expect_product]
      simp only [Fintype.expect_const,rate]
  simp_rw [h]
  rw [disjoint_product univ (fun i x => e i = x) f
    (fun i _ j _ x hx hy => he (hx.trans hy.symm))
    (fun i _ g g' h => congrArg (fun y => flag (P y)) (h _ rfl))]
  simp_rw [hm,prod_const,card_univ]

end Independence

private theorem edge_eq [LinearOrder V] {v u x y : V}
    (h : (min v u,max v u) = (min x y,max x y)) :
    (v = x ∧ u = y) ∨ (v = y ∧ u = x) := by
  rcases le_total v u with h₁|h₁ <;> rcases le_total x y with h₂|h₂ <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right,h₁,h₂,Prod.mk.injEq] at h <;>
    tauto

variable [Fintype V] [LinearOrder V]

omit [Nonempty Ω] in
private theorem rate_nn (P : Ω → Prop) : 0 ≤ rate P := by
  refine expect_nonneg fun _ _ => ?_
  unfold flag
  split <;> norm_num

/-- The first moment bound, with one sampled coordinate per unordered pair. -/
theorem rand_clique (P : Ω → Prop) (k : ℕ) :
    (𝔼 g : V × V → Ω, flag (hasClique (rand P g) k)) ≤
      (Fintype.card V : ℝ)^k * rate P ^ k.choose 2 := by
  let T := {p : Fin k × Fin k // p.1 < p.2}
  let e (x : Fin k → V) (p : T) :=
    (min (x p.val.1) (x p.val.2), max (x p.val.1) (x p.val.2))
  let E (x : Fin k → V) (g : V × V → Ω) := Injective x ∧ ∀ p, P (g (e x p))
  calc
    _ ≤ Fintype.card (Fin k → V) * rate P ^ k.choose 2 := by
      apply flag_union_bound _ E
      · rintro g ⟨x,hx⟩
        exact ⟨x,fun i j h => Classical.byContradiction fun hn => (hx i j hn).1 h,
          fun p => (hx _ _ p.property.ne).2⟩
      intro x
      by_cases hx : Injective x
      · have he : Injective (e x) := by
          rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨a,b⟩,hab⟩ h
          rcases edge_eq h with h'|h'
          · exact Subtype.ext (Prod.ext (hx h'.1) (hx h'.2))
          · have hi : i = b := hx h'.1
            have hj : j = a := hx h'.2
            exact False.elim (lt_asymm (show i < j from hij) (by rw [hi,hj]; exact hab))
        have hc : Fintype.card T = k.choose 2 := by
          unfold T
          rw [Fintype.card_subtype,Fintype.card_product_filter_lt,Fintype.card_fin]
        simpa only [E,hx,true_and,hc] using (entries_mass P _ he).le
      · apply expect_le univ_nonempty
        intro g _
        simpa only [E,hx,false_and,flag,ite_false] using pow_nonneg (rate_nn P) (k.choose 2)
    _ = _ := by rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

omit [Fintype V] [LinearOrder V] in
private theorem list_code (W : Finset V) {w : ℕ} (hW : W.card ≤ w) :
    ∃ f : Fin w → Option V, listed f = W := by
  let f (j : Fin w) := if h : j.val < W.card then
    some (W.equivFin.symm ⟨j.val,h⟩).val else none
  refine ⟨f,?_⟩
  ext v
  simp only [listed,mem_eraseNone,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    unfold f at hj
    split at hj
    · exact Option.some.inj hj ▸ (W.equivFin.symm _).property
    · contradiction
  · intro hv
    let j := W.equivFin ⟨v,hv⟩
    refine ⟨⟨j.val,j.isLt.trans_le hW⟩,?_⟩
    simp only [f,dite_eq_left j.isLt,Fin.eta,j,Equiv.symm_apply_apply]

omit [Fintype V] [LinearOrder V] in
private theorem listed_le {w : ℕ} (f : Fin w → Option V) : (listed f).card ≤ w := by
  unfold listed
  exact (card_eraseNone_le _).trans (card_image_le.trans (by simp))

private theorem star_mass (P : Ω → Prop) (W : Finset V) {v : V} (hv : v ∉ W) :
    (𝔼 g : V × V → Ω, flag (∀ u ∈ W, rand P g v u)) = rate P ^ W.card := by
  let e (u : ↥W) := (min v u.val,max v u.val)
  have he : Injective e := by
    intro i j h
    rcases edge_eq h with h'|h'
    · exact Subtype.ext h'.2
    · exact False.elim (hv (h'.1.symm ▸ j.property))
  have hs (g : V × V → Ω) : (∀ u ∈ W, rand P g v u) ↔ ∀ u, P (g (e u)) :=
    ⟨fun h u => (h u u.property).2, fun h u hu => ⟨fun hh => hv (hh ▸ hu),h ⟨u,hu⟩⟩⟩
  simp_rw [hs,entries_mass P e he,Fintype.card_coe]

private theorem star_moment (P : Ω → Prop) (W : Finset V) {v : V} (hv : v ∉ W) :
    (𝔼 g : V × V → Ω, Real.exp (-flag (∀ u ∈ W, rand P g v u))) ≤
      Real.exp (-(rate P ^ W.card / 2)) := by
  have h (p : Prop) : Real.exp (-flag p) = 1 - (1 - Real.exp (-1)) * flag p := by
    by_cases hp : p <;> simp [flag,hp]
  simp_rw [h]
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect,star_mass P W hv]
  refine le_trans ?_ (Real.one_sub_le_exp_neg _)
  have hh : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
  linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg (rate_nn P) W.card)]

/-- The indicators for different candidates outside W are independent. -/
private theorem stars_moment (P : Ω → Prop) (W S : Finset V) (hs : ∀ v ∈ S, v ∉ W) :
    (𝔼 g : V × V → Ω, Real.exp (-((S.filter
      (fun v => ∀ u ∈ W, rand P g v u)).card : ℝ))) ≤
      Real.exp (-(S.card * rate P ^ W.card / 2)) := by
  let f (v : V) (g : V × V → Ω) := Real.exp (-flag (∀ u ∈ W, rand P g v u))
  let L (v : V) (p : V × V) := ∃ u ∈ W, (min v u,max v u) = p
  have hd : ∀ v ∈ S, ∀ x ∈ S, ∀ p, L v p → L x p → v = x := by
    rintro v hv x _ p ⟨u,hu,h⟩ ⟨y,hy,h'⟩
    rcases edge_eq (h.trans h'.symm) with he|he
    · exact he.1
    · exact False.elim (hs v hv (he.1 ▸ hy))
  have hl : ∀ v ∈ S, ∀ g h, (∀ x, L v x → g x = h x) → f v g = f v h := by
    intro v _ g h he
    have hh (u) (hu : u ∈ W) : rand P g v u ↔ rand P h v u := by
      rw [rand,rand,he _ ⟨u,hu,rfl⟩]
    simp only [f,show (∀ u ∈ W, rand P g v u) ↔ (∀ u ∈ W, rand P h v u)
      from forall_congr' fun u => forall_congr' (hh u)]
  have hp (g : V × V → Ω) : Real.exp (-((S.filter
      (fun v => ∀ u ∈ W, rand P g v u)).card : ℝ)) = ∏ v ∈ S, f v g := by
    simp only [f,← Real.exp_sum,flag,sum_neg_distrib,← sum_boole]
    congr 2
    refine sum_congr rfl fun v _ => ?_
    by_cases h : ∀ u ∈ W, rand P g v u <;> simp [h]
  simp_rw [hp]
  rw [disjoint_product S L f hd hl]
  calc
    _ ≤ ∏ _v ∈ S, Real.exp (-(rate P ^ W.card / 2)) :=
      prod_le_prod₀ (fun v _ => expect_nonneg fun g _ => (Real.exp_pos _).le)
        (fun v hv => star_moment P W (hs v hv))
    _ = _ := by rw [prod_const,← Real.exp_nat_mul]; congr 1; ring

/-- Use only the portion of the list outside W, so all queried pairs are distinct. -/
private theorem row_tail (P : Ω → Prop) (B : V → Prop) (W : Finset V) (a w D : ℕ)
    (hB : a ≤ (univ.filter B).card) (hw : W.card ≤ w) :
    (𝔼 g : V × V → Ω, flag (¬∃ U : Finset V, D ≤ U.card ∧
      ∀ v ∈ U, B v ∧ ∀ u ∈ W, rand P g v u)) ≤
      Real.exp ((D:ℝ) - ((a-w : ℕ):ℝ) * rate P ^ w / 2) := by
  let S := univ.filter B \ W
  let U (g : V × V → Ω) := S.filter (fun v => ∀ u ∈ W, rand P g v u)
  have hs : a-w ≤ S.card := (tsub_le_tsub hB hw).trans (le_card_sdiff W _)
  have hp : rate P ≤ 1 := by
    refine expect_le univ_nonempty fun _ _ => ?_
    unfold flag
    split <;> norm_num
  calc
    _ ≤ Real.exp D * (𝔼 g, Real.exp (-((U g).card : ℝ))) := by
      rw [mul_expect]
      refine expect_le_expect fun g _ => ?_
      rw [← Real.exp_add,flag]
      split
      · rename_i hfail
        have hlt : (U g).card < D := by
          refine lt_of_not_ge fun h => hfail ⟨U g,h,?_⟩
          intro v hv
          obtain ⟨hv',hgood⟩ := mem_filter.mp hv
          exact ⟨(mem_filter.mp (mem_sdiff.mp hv').1).2,hgood⟩
        rw [Real.one_le_exp_iff,← sub_eq_add_neg,sub_nonneg]
        exact_mod_cast hlt.le
      · exact (Real.exp_pos _).le
    _ ≤ Real.exp D * Real.exp (-(S.card * rate P ^ W.card / 2)) :=
      mul_le_mul_of_nonneg_left (stars_moment P W S fun _ h => (mem_sdiff.mp h).2)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp,← sub_eq_add_neg]
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_right (mul_le_mul (by exact_mod_cast hs)
        (pow_le_pow_of_le_one (rate_nn P) hp hw) (pow_nonneg (rate_nn P) _) (by positivity))
        (by norm_num)

/-- Simultaneously guarantee D common neighbors for each row and each
set of size at most w. Row lists are arbitrary and may overlap. -/
theorem rand_many [Fintype ι] (P : Ω → Prop) (A : ι → V → Prop) (a w D : ℕ)
    (hA : ∀ i, a ≤ (univ.filter (A i)).card) :
    (𝔼 g : V × V → Ω, flag (¬ Many (rand P g) A w D)) ≤
      loss (Fintype.card V) (Fintype.card ι) w
        (Real.exp ((D:ℝ) - ((a-w : ℕ):ℝ) * rate P ^ w / 2)) := by
  let E (q : ι × (Fin w → Option V)) (g : V × V → Ω) := ¬∃ U : Finset V,
    D ≤ U.card ∧ ∀ v ∈ U, A q.1 v ∧ ∀ u ∈ listed q.2, rand P g v u
  calc
    _ ≤ Fintype.card (ι × (Fin w → Option V)) *
          Real.exp ((D:ℝ) - ((a-w : ℕ):ℝ) * rate P ^ w / 2) := by
      apply flag_union_bound _ E
      · intro g h
        by_contra hn
        apply h
        intro i W hw
        obtain ⟨f,rfl⟩ := list_code W hw
        exact Classical.byContradiction fun h' => hn ⟨(i,f),h'⟩
      · rintro ⟨i,f⟩
        exact row_tail P (A i) (listed f) a w D (hA i) (listed_le f)
    _ = _ := by
      simp only [loss,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_option,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

end Ramsey.Unary
