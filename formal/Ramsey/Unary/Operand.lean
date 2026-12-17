module
public import Ramsey.Unary.Model

@[expose] public section
/-! # A charged multiplication operand survives a regular restriction

On each monomial we keep ordinary unary evaluation where its own rows
form a legal partial choice, and assign zero elsewhere. Linear extension
lets us handle cancellation before counting the rows of an operand.
-/

noncomputable section
open Finset MvPolynomial Function
open scoped Classical
namespace Ramsey.Unary

section

variable {ι V F : Type} {R : V → V → Prop} {D A : ι → V → Prop}
variable {e : (ι × V) →₀ ℕ} {S : Finset ι} {q : ℕ}

private def rows (e : (ι × V) →₀ ℕ) : Finset ι := e.support.image Prod.fst

private lemma rows_step (z : ι × V) (e : (ι × V) →₀ ℕ) :
    rows (Finsupp.single z 1 + e) = insert z.1 (rows e) := by
  simp [rows, Finsupp.support_add_eq_union]

private lemma mem_rows {i : ι} : i ∈ rows e ↔ ∃ z ∈ e.support, z.1 = i :=
  mem_image

private lemma mem_rows_step {i : ι} {z : ι × V} :
    i ∈ rows (Finsupp.single z 1 + e) ↔ i = z.1 ∨ i ∈ rows e := by
  rw [rows_step, mem_insert]

private lemma card_rows_step (z : ι × V) (e : (ι × V) →₀ ℕ) :
    (rows (Finsupp.single z 1 + e)).card ≤ (rows e).card + 1 := by
  rw [rows_step]
  exact card_insert_le _ _

private lemma valid_before {z : ι × V} (h : valid R D (Finsupp.single z 1 + e)) :
    valid R D e := by
  obtain ⟨x, hx, ha⟩ := h
  have hs : e.support ⊆ (Finsupp.single z 1 + e).support := by
    rw [Finsupp.support_add_eq_union]
    exact subset_union_right
  exact ⟨x, (grid R D).shrink (image_mono Prod.fst hs) hx, fun w hw => ha w (hs hw)⟩

/-- Distinct legal rows must name distinct vertices. -/
private lemma card_rows (irr : ∀ v, ¬ R v v) (h : valid R D e) :
    (rows e).card = (vset e).card := by
  obtain ⟨x, hx, ha⟩ := h
  have hi : Set.InjOn x (rows e) := by
    intro i hi j hj hij
    by_contra hne
    have hr := hx.2 i hi j hj hne
    rw [hij] at hr
    exact irr _ hr
  have he : (rows e).image x = vset e := by
    rw [rows, image_image]
    exact image_congr (fun z hz => ha z hz)
  rw [← he, card_image_of_injOn hi]

private lemma unpaid {B : V → Prop} {C : Finset (Finset V)}
    (miss : ¬ ∃ W ∈ C, W.card = q ∧ ∀ v ∈ W, B v)
    (irr : ∀ v, ¬ R v v) (h : valid R (filterRows A B) e)
    (pay : valid R A e → (vset e).card = q → vset e ∈ C)
    (le : (rows e).card ≤ q) : (rows e).card < q := by
  refine lt_of_le_of_ne le fun he => miss ?_
  have hv := (card_rows irr h).symm.trans he
  obtain ⟨x, hx, ha⟩ := h
  have hA : valid R A e := ⟨x, ⟨fun i hi => (hx.1 i hi).1, hx.2⟩, ha⟩
  refine ⟨vset e, pay hA hv, hv, ?_⟩
  intro v hv
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
  rw [← ha z hz]
  exact (hx.1 z.1 (mem_image_of_mem _ hz)).2

variable [Field F] {p : MvPolynomial (ι × V) F}

private def ind (x : ι → V) (z : ι × V) : F :=
  if x z.1 = z.2 then 1 else 0

private def cut (R : V → V → Prop) (D : ι → V → Prop) :
    MvPolynomial (ι × V) F →ₗ[F] Arr ι V F :=
  (basisMonomials (ι × V) F).constr F fun e x =>
    if (grid R D).K (rows e) x then eval (ind x) (monomial e 1) else 0

private lemma cut_monomial (e : (ι × V) →₀ ℕ) (c : F) (x : ι → V) :
    cut R D (monomial e c) x =
      if (grid R D).K (rows e) x then eval (ind x) (monomial e c) else 0 := by
  have h : cut R D (monomial e (1 : F)) x =
      if (grid R D).K (rows e) x then eval (ind x) (monomial e 1) else (0 : F) := by
    change cut R D (basisMonomials (ι × V) F e) x = _
    rw [cut, Module.Basis.constr_basis]
  have hc : monomial e c = c • monomial e (1 : F) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hc, map_smul, Pi.smul_apply, h]
  split <;> simp [MvPolynomial.smul_eq_C_mul]

private lemma cut_one : cut R D (1 : MvPolynomial (ι × V) F) = 1 := by
  funext x
  rw [← C_1, ← monomial_zero', cut_monomial, rows, Finsupp.support_zero, image_empty,
      ite_eq_left ((grid R D).empty x), monomial_zero', C_1, map_one, Pi.one_apply]

private lemma cut_invalid (h : ¬ valid R D e) (c : F) :
    cut R D (monomial e c) = 0 := by
  funext x
  rw [cut_monomial, Pi.zero_apply]
  split
  · next hx =>
      have hbad : ¬ ∀ z ∈ e.support, x z.1 = z.2 := fun ha => h ⟨x, hx, ha⟩
      push Not at hbad
      obtain ⟨z, hz, hne⟩ := hbad
      rw [eval_monomial, Finsupp.prod]
      have he := Finsupp.mem_support_iff.mp hz
      rw [prod_eq_zero hz (by simp [ind, hne, he]), mul_zero]
  · rfl

private lemma cut_agrees (scope : ∀ e ∈ p.support, rows e ⊆ S)
    (x : ι → V) (hx : (grid R D).K S x) : cut R D p x = eval (ind x) p := by
  rw [p.as_sum, map_sum, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun e he => ?_
  rw [cut_monomial, ite_eq_left ((grid R D).shrink (scope e he) hx)]

private def bounded (R : V → V → Prop) (D : ι → V → Prop) (q : ℕ)
    (p : MvPolynomial (ι × V) F) : Prop :=
  ∀ e ∈ p.support, valid R D e → (rows e).card ≤ q

private lemma bounded_step (z : ι × V) (hb : bounded R D q p) :
    bounded R D (q+1) (X z * p) := by
  intro d hd hv
  rw [support_X_mul] at hd
  obtain ⟨e, he, rfl⟩ := mem_map.mp hd
  exact (card_rows_step z e).trans (Nat.succ_le_succ (hb e he (valid_before (z := z) hv)))

variable [DecidableEq ι]

private lemma cut_box_monomial (hs : rows e ⊆ S) (c : F) :
    cut R D (monomial e c) ∈ boxSpace (base V F) S := by
  refine mem_box.mpr fun i hi x u v => ?_
  have eq : ∀ j ∈ rows e, update x i u j = update x i v j := by
    intro j hj
    have hne : j ≠ i := fun h => hi (h ▸ hs hj)
    rw [update_of_ne hne, update_of_ne hne]
  have iff : (grid R D).K (rows e) (update x i u) ↔ (grid R D).K (rows e) (update x i v) :=
    ⟨(grid R D).locality eq, (grid R D).locality (fun j hj => (eq j hj).symm)⟩
  change cut R D (monomial e c) (update x i u) = cut R D (monomial e c) (update x i v)
  rw [cut_monomial, cut_monomial, if_congr iff _ (Eq.refl (0 : F))]
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  congr 1
  refine prod_congr rfl fun z hz => ?_
  simp only [ind, eq z.1 (mem_rows.mpr ⟨z, hz, rfl⟩)]

private lemma cut_box (scope : ∀ e ∈ p.support, rows e ⊆ S) :
    cut R D p ∈ boxSpace (base V F) S := by
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun e he => cut_box_monomial (scope e he) _

private lemma cut_width (hb : bounded R D q p) :
    cut R D p ∈ widthSpace (base V F) q := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  by_cases hv : valid R D e
  · exact box_le_width _ (hb e he hv) (cut_box_monomial (Subset.refl _) _)
  rw [cut_invalid hv]
  exact Submodule.zero_mem _

private lemma scoped_invariant (hs : S.card ≤ q)
    (scope : ∀ z ∈ p.vars, z.1 ∈ S)
    (zero : ∀ x : ι → V, (grid R D).K S x → eval (ind x) p = 0) :
    bounded R D q p ∧ cut R D p ∈ idealSpace (base V F) (grid R D) q := by
  have sub : ∀ e ∈ p.support, rows e ⊆ S := by
    intro e he i hi
    obtain ⟨z, hz, rfl⟩ := mem_rows.mp hi
    exact scope z (support_subset_vars_of_mem_support he hz)
  refine ⟨fun e he _ => (card_le_card (sub e he)).trans hs, part_le_ideal _ _ hs ?_⟩
  exact ⟨fun x hx => (cut_agrees sub x hx).trans (zero x hx), cut_box sub⟩

private lemma initial_invariant [Fintype V] (B : V → Prop) (hq : 2 ≤ q) (hp : Initial R A p) :
    bounded R (filterRows A B) q p ∧
      cut R (filterRows A B) p ∈ idealSpace (base V F) (grid R (filterRows A B)) q := by
  have one (i : ι) : ({i} : Finset ι).card ≤ q := by simp; omega
  cases hp with
  | boolean z =>
    apply scoped_invariant (one z.1)
    · intro w hw
      have hx : w ∈ (X z : MvPolynomial (ι × V) F).vars :=
        (mem_union.mp (vars_sub_subset _ hw)).elim (fun h => vars_pow _ _ h) id
      simp only [vars_X, mem_singleton] at hx
      exact mem_singleton.mpr (congrArg Prod.fst hx)
    · intro x _
      by_cases h : x z.1 = z.2 <;> simp [ind, h]
  | row i =>
    apply scoped_invariant (one i)
    · intro z hz
      rcases mem_union.mp (vars_sub_subset _ hz) with h | h
      · obtain ⟨v, _, hv⟩ := mem_biUnion.mp (vars_sum_subset _ _ h)
        simp only [vars_X, mem_singleton] at hv
        simp [hv]
      · simp at h
    · intro x _
      simp [ind]
  | @forbidden i j hij u v hr =>
    have hs : ({i,j} : Finset ι).card ≤ q := by simpa [hij] using hq
    apply scoped_invariant hs
    · intro z hz
      have h := vars_mul _ _ hz
      simp only [vars_X, mem_union, mem_singleton] at h
      rcases h with rfl | rfl <;> simp
    · intro x hx
      have h : ¬ (x i = u ∧ x j = v) := by
        rintro ⟨rfl, rfl⟩
        exact hr (hx.2 i (by simp) j (by simp) hij)
      by_cases hu : x i = u
      · have hv : x j ≠ v := fun hv => h ⟨hu, hv⟩
        simp [ind, hv]
      · simp [ind, hu]
  | @single i u v huv =>
    apply scoped_invariant (one i)
    · intro z hz
      have h := vars_mul _ _ hz
      simp only [vars_X, mem_union, mem_singleton] at h
      rcases h with rfl | rfl <;> simp
    · intro x _
      by_cases hu : x i = u <;> simp [ind, hu, huv]
  | @outside i v ha =>
    apply scoped_invariant (one i)
    · intro z hz
      simp only [vars_X, mem_singleton] at hz
      simp [hz]
    · intro x hx
      have he : x i ≠ v := fun h => ha (h ▸ (hx.1 i (by simp)).1)
      simp [ind, he]

/-- Multiplication and projection agree modulo the local ideal. For an
invalid operand both terms vanish. Otherwise their difference is supported
on at most one extra row and is zero on legal choices of those rows. -/
private lemma cut_step_monomial (z : ι × V) (c : F)
    (hb : valid R D e → (rows e).card ≤ q) :
    cut R D (X z * monomial e c) -
      gate z.1 (fun v => if v = z.2 then 1 else 0) (cut R D (monomial e c)) ∈
        idealSpace (base V F) (grid R D) (q+1) := by
  have hm : X z * monomial e c = monomial (Finsupp.single z 1 + e) c := by
    rw [X, monomial_mul_monomial, one_mul]
  rw [hm]
  by_cases hv : valid R D e
  · have hs := (card_rows_step z e).trans (Nat.succ_le_succ (hb hv))
    have sub : rows e ⊆ rows (Finsupp.single z 1 + e) :=
      fun _ hi => mem_rows_step.mpr (Or.inr hi)
    apply part_le_ideal _ _ hs
    constructor
    · intro x hx
      rw [Pi.sub_apply, gate_apply, cut_monomial, cut_monomial,
        ite_eq_left hx, ite_eq_left ((grid R D).shrink sub hx), ← hm, map_mul, eval_X]
      exact sub_self _
    · refine Submodule.sub_mem _ (cut_box_monomial (Subset.refl _) _) ?_
      refine mem_box.mpr fun i hi => gate_low _ ?_ ?_
      · exact fun h => hi (mem_rows_step.mpr (Or.inl h.symm))
      · exact mem_box.mp (cut_box_monomial sub _) i hi
  · have hm' : ¬ valid R D (Finsupp.single z 1 + e) := fun h => hv (valid_before h)
    rw [cut_invalid hv, cut_invalid hm', map_zero, sub_zero]
    exact Submodule.zero_mem _

private lemma cut_step (z : ι × V) (hb : bounded R D q p)
    (hi : cut R D p ∈ idealSpace (base V F) (grid R D) q) :
    cut R D (X z * p) ∈ idealSpace (base V F) (grid R D) (q+1) := by
  have hg := gate_ideal (i := z.1) (fun v => if v = z.2 then 1 else 0) hi
  apply (Submodule.sub_mem_iff_left _ hg).mp
  rw [p.as_sum, mul_sum, map_sum, map_sum, map_sum, ← sum_sub_distrib]
  exact Submodule.sum_mem _ fun e he => cut_step_monomial z _ (hb e he)

variable [Fintype ι] [Fintype V] {C : Finset (Finset V)}

private lemma invariant (B : V → Prop) (irr : ∀ v, ¬ R v v) (hq : 2 ≤ q)
    (reg : ∀ S : Finset ι, S.card ≤ q → Regular (base V F) (grid R (filterRows A B)) S)
    (miss : ¬ ∃ W ∈ C, W.card = q ∧ ∀ v ∈ W, B v)
    (h : Proves R A q C p) :
    bounded R (filterRows A B) q p ∧
      cut R (filterRows A B) p ∈ idealSpace (base V F) (grid R (filterRows A B)) q := by
  induction h with
  | input hp => exact initial_invariant B hq hp
  | linear a b _ _ ih it =>
    constructor
    · intro e he hv
      rcases mem_union.mp (support_add he) with h | h
      · exact ih.1 e (support_smul h) hv
      · exact it.1 e (support_smul h) hv
    · rw [map_add, map_smul, map_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih.2) (Submodule.smul_mem _ _ it.2)
  | @times p z _ pay ih =>
    have hb : bounded R (filterRows A B) (q-1) p := by
      intro e he hv
      exact Nat.le_sub_one_of_lt (unpaid miss irr hv (pay e he) (ih.1 e he hv))
    have eq : q-1+1 = q := by omega
    have top : ∀ S : Finset ι, S.card = q-1+1 →
        Regular (base V F) (grid R (filterRows A B)) S :=
      fun S hs => reg S (hs.trans eq).le
    have hi : cut R (filterRows A B) p ∈
        idealSpace (base V F) (grid R (filterRows A B)) (q-1) := by
      exact descend top ⟨by rw [eq]; exact ih.2, cut_width hb⟩
    rw [← eq]
    exact ⟨bounded_step z hb, cut_step z hb hi⟩

private lemma one_not_ideal [Nonempty V]
    (reg : ∀ S : Finset ι, S.card ≤ q → Regular (base V F) (grid R D) S) :
    (1 : Arr ι V F) ∉ idealSpace (base V F) (grid R D) q := by
  induction q with
  | zero =>
    rw [ideal_zero]
    intro h
    have he : (1 : Arr ι V F) = 0 := h
    exact one_ne_zero (congrFun he (fun _ => Classical.arbitrary V))
  | succ q ih =>
    intro h
    apply ih (fun S hs => reg S (hs.trans (Nat.le_succ _)))
    refine descend (fun S hs => reg S hs.le) ⟨h, ?_⟩
    apply box_le_width (base V F) (show (∅ : Finset ι).card ≤ q by simp)
    exact mem_box.mpr fun _ _ _ _ _ => rfl

end

/-- If restricting the lists to B preserves regularity through q rows,
the charged family contains a set of q vertices all in B. -/
theorem hit_of_regular {ι V F : Type} [DecidableEq ι] [Fintype ι] [Fintype V]
    [Nonempty V] [Field F] {R : V → V → Prop} {A : ι → V → Prop} {q : ℕ}
    {C : Finset (Finset V)} (B : V → Prop) (irr : ∀ v, ¬ R v v) (hq : 2 ≤ q)
    (reg : ∀ S : Finset ι, S.card ≤ q → Regular (base V F) (grid R (filterRows A B)) S)
    (h : Proves R A q C (1 : MvPolynomial (ι × V) F)) :
    ∃ W ∈ C, W.card = q ∧ ∀ v ∈ W, B v := by
  by_contra miss
  have hi := (invariant B irr hq reg miss h).2
  rw [cut_one] at hi
  exact one_not_ideal reg hi

end Ramsey.Unary
