module
public import Ramsey.AdaptiveCode.PolynomialGoal

/-! # From degree-bounded operands to a row dictionary

An exponent on pairs of labels splits into one finitely supported exponent
per row. Both the product identity and the degree identity hold with an
arbitrary feature index type. Only the row index type is finite.
-/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {ι ξ V F : Type} [Field F]

/-- Retain the exact exponents of each feature, including repeated powers. -/
def rowFactors (z : ι → ξ → V → F) (e : (ι × ξ) →₀ ℕ) : ι → V → F :=
  fun i => rowMonomial (z i) (e.curry i)

theorem read_one (z : ι → ξ → V → F) : read z 1 = 1 := by
  funext x
  exact map_one _

theorem read_linear (z : ι → ξ → V → F) (p q : MvPolynomial (ι × ξ) F) (a b : F) :
    read z (a • p + b • q) = a • read z p + b • read z q := by
  funext x
  simp [read, MvPolynomial.smul_eq_C_mul]

theorem read_X_mul (z : ι → ξ → V → F) (p : MvPolynomial (ι × ξ) F) (i : ι) (j : ξ) :
    read z (X (i,j) * p) = gate i (z i j) (read z p) := by
  funext x
  simp [read, gate_apply]

variable [Fintype ι]

/-- Finite-support product decomposition with no finiteness condition on ξ. -/
theorem prod_rows {M : Type} [CommMonoid M] (e : (ι × ξ) →₀ ℕ)
    (f : ι → ξ → ℕ → M) :
    e.prod (fun p n => f p.1 p.2 n) = ∏ i, (e.curry i).prod (f i) := by
  have split (u : ι →₀ ξ →₀ ℕ) :
      u.uncurry.prod (fun p n => f p.1 p.2 n) = u.prod (fun i a => a.prod (f i)) := by
    simp only [Finsupp.prod, Finsupp.uncurry, Finset.prod_disjiUnion,
      Finset.prod_map, Function.Embedding.sectR_apply]
    rfl
  have h := split e.curry
  rw [Finsupp.uncurry_curry, Finsupp.prod_fintype e.curry _ (fun _ => by simp)] at h
  exact h

theorem sum_row_degree (e : (ι × ξ) →₀ ℕ) : (∑ i, (e.curry i).degree) = e.degree := by
  have h := Finsupp.sum_curry_index e (fun _ _ n => n)
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
  exact h

/-- Each formal monomial evaluates to a coefficient times one tensor. -/
theorem read_monomial (z : ι → ξ → V → F) (e : (ι × ξ) →₀ ℕ) (c : F) :
    read z (monomial e c) = c • tensor (rowFactors z e) := by
  funext x
  rw [read, eval_monomial, Pi.smul_apply, smul_eq_mul]
  exact congrArg (c * ·) (prod_rows e (fun i j n => z i j (x i) ^ n))

/-- An explicit expansion on the support of the given polynomial. -/
theorem read_expand (z : ι → ξ → V → F) (p : MvPolynomial (ι × ξ) F) :
    read z p = ∑ e ∈ p.support, p.coeff e • tensor (rowFactors z e) := by
  simp_rw [← read_monomial]
  funext x
  rw [Finset.sum_apply]
  unfold read
  conv_lhs => rw [p.as_sum, map_sum]

/-- A single dictionary may be reused across many multiplication operands. -/
theorem read_mem_products {C : Type} (z : ι → ξ → V → F) (p : MvPolynomial (ι × ξ) F)
    (D : C → ι → V → F) (h : ∀ e ∈ p.support, ∃ c, D c = rowFactors z e) :
    read z p ∈ products D := by
  rw [read_expand]
  refine Submodule.sum_mem _ fun e he => ?_
  obtain ⟨c,hc⟩ := h e he
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, congrArg tensor hc⟩)

variable {d t : ℕ}

/-- The strict inequality is retained even at t = 0, when its premise
is impossible for every polynomial operand. -/
theorem heavyRows_lt (e : (ι × ξ) →₀ ℕ) (h : e.degree < t*(d+1)) :
    #{i | d < (e.curry i).degree} < t := by
  let S := univ.filter fun i => d < (e.curry i).degree
  have hs : S.card * (d+1) < t*(d+1) := calc
    _ = ∑ _i ∈ S, (d+1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ S, (e.curry i).degree := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ ∑ i, (e.curry i).degree := sum_le_sum_of_subset (subset_univ S)
    _ = e.degree := sum_row_degree e
    _ < _ := h
  exact Nat.lt_of_mul_lt_mul_right hs

theorem rowFactors_few (z : ι → ξ → V → F) (e : (ι × ξ) →₀ ℕ)
    (h : e.degree < t*(d+1)) :
    Few (fun i => featureSpace (z i) d) t (rowFactors z e) := by
  refine ⟨_, heavyRows_lt e h, ?_⟩
  intro i hi
  have hd : (e.curry i).degree ≤ d :=
    le_of_not_gt fun h' => hi (mem_filter.mpr ⟨mem_univ i,h'⟩)
  exact Submodule.subset_span ⟨e.curry i,hd,rfl⟩

theorem read_few (z : ι → ξ → V → F) {p : MvPolynomial (ι × ξ) F}
    (h : p.totalDegree < t*(d+1)) :
    read z p ∈ products (freeDict (fun i => featureSpace (z i) d) t) := by
  refine read_mem_products z p _ fun e he => ?_
  exact ⟨⟨rowFactors z e, rowFactors_few z e ((le_totalDegree he).trans_lt h)⟩, rfl⟩

/-- Only the old line of a multiplication step needs a degree bound. -/
theorem polynomial : PolynomialGoal := by
  intro ι V F ξ _ _ K z d t p hp
  induction hp with
  | input h => exact .input h
  | linear a b _ _ ih jh =>
    rw [read_linear]
    exact .linear a b ih jh
  | times i j _ hd ih =>
    rw [read_X_mul]
    exact .times i (z i j) ih (read_few z hd)

end Ramsey.AdaptiveCode
