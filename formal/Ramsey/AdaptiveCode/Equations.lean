module
public import Ramsey.AdaptiveCode.EquationGoal
public import Ramsey.AdaptiveCode.Polynomial

/-! # Equation lines and support indicators as atoms of a grid filtration -/
@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {ι V F ξ : Type} [Field F] {a s n Q : ℕ}

lemma feature_mul {u : ξ → V → F} {b : ℕ} {f g : V → F}
    (hf : f ∈ featureSpace u a) (hg : g ∈ featureSpace u b) :
    f * g ∈ featureSpace u (a+b) := by
  refine Submodule.span_induction (p := fun y _ => y*g ∈ featureSpace u (a+b)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨e,he,rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => rowMonomial u e * y ∈ featureSpace u (a+b)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨d,hd,rfl⟩
      refine Submodule.subset_span ⟨e+d,by rw [map_add]; exact Nat.add_le_add he hd,?_⟩
      ext x
      simp only [Pi.mul_apply,rowMonomial]
      exact (Finsupp.prod_add_index (fun i _ => pow_zero (u i x))
        (fun i _ => pow_add (u i x))).symm
    · simp
    · intro _ _ _ _ h h'; rw [mul_add]; exact Submodule.add_mem _ h h'
    · intro _ _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  · simp
  · intro _ _ _ _ h h'; rw [add_mul]; exact Submodule.add_mem _ h h'
  · intro _ _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

def features (z : ξ → V → F) : Filtration F V where
  V := featureSpace z
  mono _ _ h := Submodule.span_mono (by
    rintro _ ⟨e,he,rfl⟩
    exact ⟨e,he.trans h,rfl⟩)
  one := Submodule.subset_span ⟨0,by simp,by ext; simp [rowMonomial]⟩
  mul := feature_mul

variable [Fintype ι] {z : ι → ξ → V → F} {K : Family ι V}

lemma read_level {p : MvPolynomial (ι × ξ) F} (h : p.totalDegree ≤ a) :
    read z p ∈ gridLevel (features ∘ z) a := by
  rw [read_expand]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun i => (e.curry i).degree,rowFactors z e,?_,?_,rfl⟩)
  · rw [sum_row_degree]
    exact (le_totalDegree he).trans h
  · exact fun i => Submodule.subset_span ⟨e.curry i,le_rfl,rfl⟩

lemma Filtration.power {X : Type} (A : Filtration F X) {f : X → F}
    (h : f ∈ A.V a) (b : ℕ) : f^b ∈ A.V (b*a) := by
  induction b with
  | zero => rw [pow_zero,zero_mul]; exact A.one
  | succ b ih => rw [pow_succ,Nat.succ_mul]; exact A.mul ih h

variable [Fintype F]

def tests (z : ι → ξ → V → F) (L : Set (MvPolynomial (ι × ξ) F)) :=
  Submodule.span F ((fun p => (1:Arr ι V F) - read z p ^ (Fintype.card F-1)) '' L)

lemma tests_level {L : Set (MvPolynomial (ι × ξ) F)} (h : ∀ p ∈ L, p.totalDegree ≤ a)
    (hq : Fintype.card F ≤ Q) :
    tests z L ≤ (levels (features ∘ z) (Q*a)).V 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  let A := levels (features ∘ z) 1
  have he : (levels (features ∘ z) (Q*a)).V 1 = A.V (Q*a) := by simp [levels,A]
  rw [he]
  have ha : read z p ∈ A.V a := by simpa [A,levels] using read_level (z := z) (h p hp)
  exact Submodule.sub_mem _ (A.mono (Nat.zero_le _) A.one)
    (A.mono (Nat.mul_le_mul_right _ (by omega)) (A.power ha (Fintype.card F-1)))

omit [Fintype ι] in
lemma tests_eval (L : Set (MvPolynomial (ι × ξ) F)) (x : ι → V) :
    (∀ f ∈ tests z L, f x = 0) ↔ ∀ p ∈ L, read z p x ≠ 0 := by
  constructor
  · intro h p hp he
    have hu := h _ (Submodule.subset_span ⟨p,hp,rfl⟩)
    have hc : Fintype.card F - 1 ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
    simp [he,zero_pow hc] at hu
  · intro h f hf
    refine Submodule.span_induction (p := fun f _ => f x = 0) ?_ rfl ?_ ?_ hf
    · rintro _ ⟨p,hp,rfl⟩
      simp [FiniteField.pow_card_sub_one_eq_one _ (h p hp)]
    · intro _ _ _ _ h h'; simp [h,h']
    · intro _ _ _ h; simp [h]

omit [Fintype ι] in
lemma atom_ne_zero (L : Set (MvPolynomial (ι × ξ) F)) (x : ι → V) :
    atom (tests z L) x ≠ 0 ↔ ∀ p ∈ L, read z p x ≠ 0 := by
  simp [atom,tests_eval L x]

def Equations.sum (π : Equations K z a n) (hq : Fintype.card F ≤ Q) :
    SumDerivation (levels (features ∘ z) (Q*a)) (violation K) n n where
  family i := tests z (π.line i)
  bound i := tests_level (π.deg i) hq
  line i := atom (tests z (π.line i))
  shape i := Submodule.subset_span ⟨i,rfl⟩
  rule i := by
    simpa only [atom_ne_zero] using π.rule i
  root := by
    obtain ⟨i,hi⟩ := π.root
    exact ⟨i,funext fun x => ite_eq_left ((tests_eval _ x).mpr (hi x))⟩

omit [Fintype ι] [Fintype F] in
lemma eval_list_nonzero (L : List (MvPolynomial (ι × ξ) F)) (x : ι → V) :
    read z L.prod x ≠ 0 ↔ ∀ p ∈ L, read z p x ≠ 0 := by
  induction L with
  | nil => simp [read]
  | cons p L ih =>
    rw [List.prod_cons,show read z (p * L.prod) x = read z p x * read z L.prod x from
      map_mul _ _ _, mul_ne_zero_iff, ih]
    simp

omit [Fintype ι] in
lemma product_eq_atom (L : List (MvPolynomial (ι × ξ) F)) :
    productIndicator z L = atom (tests z {p | p ∈ L}) := by
  funext x
  have h := (tests_eval (z := z) {p | p ∈ L} x).trans (eval_list_nonzero L x).symm
  by_cases hx : read z L.prod x = 0
  · have hc : Fintype.card F - 1 ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
    simp only [atom,h,productIndicator,hx,ne_eq,not_true_eq_false,ite_false,zero_pow hc]
  · simp only [atom,h,productIndicator,ite_eq_left hx,FiniteField.pow_card_sub_one_eq_one _ hx]

def IndicatorProof.sum (π : IndicatorProof K z a s n) (hq : Fintype.card F ≤ Q) :
    SumDerivation (levels (features ∘ z) (Q*a)) (violation K) s n where
  family j := tests z {p | p ∈ π.terms j}
  bound j := tests_level (π.deg j) hq
  line := π.line
  shape i := by simpa only [product_eq_atom] using π.shape i
  rule := π.rule
  root := π.root

end Ramsey.AdaptiveCode
