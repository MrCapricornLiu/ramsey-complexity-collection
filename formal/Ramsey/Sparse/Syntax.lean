module
public import Ramsey.Sparse.Model

@[expose] public section

/-! # Polynomial calculus resolution over any field

Each variable has two independent formal copies. On the Boolean cube the
positive copy evaluates to the bit and the negative copy to its complement.
Initial lines may be arbitrary polynomials with the same Boolean function
as a member of the given input set or as zero. This includes alternative
axioms such as the product of opposite literals. The inference rules and
the target use exact polynomial identities.

The sparse simulation charges only monomials in lines actually used as
multiplication operands. Their signed supports forget positive exponents.
A support may contain both signs of a variable, in which case its function
vanishes. The counts also allow such terms.
-/

noncomputable section
open scoped Classical BigOperators
open Finset MvPolynomial
namespace Ramsey.Sparse

variable {σ F : Type} [Field F] {n : ℕ}

abbrev SignedPoly (σ F : Type) [Field F] := MvPolynomial (σ × Bool) F

/-- The polynomial ring uses formal variables for both signs. -/
def signedEval (P : SignedPoly σ F) : Func σ F :=
  fun x => eval (fun l => lit F l x) P

/-- The standard substitution in the original polynomial ring. -/
def literalPolynomial (F : Type) [Field F] (l : σ × Bool) : MvPolynomial σ F :=
  if l.2 then X l.1 else 1 - X l.1

theorem signedEval_subst (P : SignedPoly σ F) :
    signedEval P = booleanEval (bind₁ (literalPolynomial F) P) := by
  funext a
  let x : σ → F := fun z => if a z then 1 else 0
  have hx : (fun l : σ × Bool => lit F l a) = fun l => aeval x (literalPolynomial F l) := by
    funext l
    cases h : l.2 <;> simp [lit, bit, literalPolynomial, h, x]
  change aeval (fun l => lit F l a) P = aeval x (bind₁ (literalPolynomial F) P)
  rw [aeval_bind₁, hx]

/-- A designated rule at one node. Storing the rule as data records the
chosen predecessor even when the same polynomial has several derivations. -/
inductive PCRStep (A : Set (MvPolynomial σ F)) (line : Fin n → SignedPoly σ F)
    (i : Fin n) : Type
  | input (p : MvPolynomial σ F) (hp : p ∈ A) (he : signedEval (line i) = booleanEval p)
  | vanish (he : signedEval (line i) = 0)
  | complement (z : σ) (he : line i = X (z,true) + X (z,false) - 1)
  | boolean (l : σ × Bool) (he : line i = X l ^ 2 - X l)
  | linear (j k : Fin n) (hj : j < i) (hk : k < i) (c d : F)
      (he : line i = c • line j + d • line k)
  | times (j : Fin n) (hj : j < i) (l : σ × Bool) (he : line i = line j * X l)

/-- An unrestricted DAG in topological order with a formal constant-one line. -/
structure PCR (A : Set (MvPolynomial σ F)) (n : ℕ) where
  line : Fin n → SignedPoly σ F
  rule : ∀ i, PCRStep A line i
  root : ∃ i, line i = 1

variable {A : Set (MvPolynomial σ F)}

def PCRStep.sources {line : Fin n → SignedPoly σ F} {i : Fin n} :
    PCRStep A line i → Finset (Fin n)
  | .times j _ _ _ => {j}
  | _ => ∅

namespace PCR

/-- A line reused for several multiplications is counted once here. -/
def operands (π : PCR A n) : Finset (Fin n) :=
  univ.biUnion fun i => (π.rule i).sources

/-- Signed supports of all monomials in multiplication operands. -/
def used (π : PCR A n) : Finset (Term σ) :=
  (π.operands.biUnion fun j => (π.line j).support).image Finsupp.support

/-- Distinct formal monomials across all lines, retaining the exponents. -/
def monomials (π : PCR A n) : Finset ((σ × Bool) →₀ ℕ) :=
  univ.biUnion fun i => (π.line i).support

/-- Signed supports across all lines. -/
def terms (π : PCR A n) : Finset (Term σ) :=
  π.monomials.image Finsupp.support

/-- Monomial occurrences after collecting coefficients separately in each line. -/
def size (π : PCR A n) : ℕ :=
  ∑ i, (π.line i).support.card

theorem mem_operands (π : PCR A n) (j : Fin n) :
    j ∈ π.operands ↔ ∃ (i : Fin n) (hj : j < i) (l : σ × Bool)
      (he : π.line i = π.line j * X l), π.rule i = .times j hj l he := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    cases hs : π.rule i with
    | times k hk l he =>
      have hj : j = k := by simpa [hs, PCRStep.sources] using hi
      subst k
      exact ⟨i,hk,l,he,hs⟩
    | _ => simp [hs, PCRStep.sources] at hi
  · rintro ⟨i,hj,l,he,hs⟩
    exact mem_biUnion.mpr ⟨i,mem_univ i,by rw [hs]; exact mem_singleton_self j⟩

theorem mem_used (π : PCR A n) (T : Term σ) :
    T ∈ π.used ↔ ∃ j ∈ π.operands, ∃ e ∈ (π.line j).support, e.support = T := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
    exact ⟨j,hj,e,h,rfl⟩
  · rintro ⟨j,hj,e,he,rfl⟩
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨j,hj,he⟩)

theorem used_subset (π : PCR A n) : π.used ⊆ π.terms := by
  intro T hT
  obtain ⟨j,_,e,hj,rfl⟩ := (π.mem_used T).mp hT
  exact mem_image_of_mem _ (mem_biUnion.mpr ⟨j,mem_univ j,hj⟩)

theorem card_used_le_operands (π : PCR A n) :
    π.used.card ≤ ∑ j ∈ π.operands, (π.line j).support.card :=
  card_image_le.trans card_biUnion_le

theorem card_used_le (π : PCR A n) : π.used.card ≤ π.terms.card :=
  card_le_card π.used_subset

theorem card_terms_le (π : PCR A n) : π.terms.card ≤ π.monomials.card :=
  card_image_le

theorem card_monomials_le (π : PCR A n) : π.monomials.card ≤ π.size :=
  card_biUnion_le

theorem card_used_le_size (π : PCR A n) : π.used.card ≤ π.size :=
  π.card_used_le.trans (π.card_terms_le.trans π.card_monomials_le)

end PCR

/-- A monomial with arbitrary powers evaluates to its coefficient times a
single subcube indicator. This also covers the constant and zero cases. -/
theorem signedEval_monomial (e : (σ × Bool) →₀ ℕ) (c : F) :
    signedEval (monomial e c) = c • cell F e.support := by
  funext x
  rw [signedEval, eval_monomial, Pi.smul_apply, smul_eq_mul, cell, Finset.prod_apply]
  congr 1
  unfold Finsupp.prod
  refine prod_congr rfl fun l hl => ?_
  have hn := Finsupp.mem_support_iff.mp hl
  cases h : l.2 <;> cases hx : x l.1 <;> simp [lit, bit, h, hx, hn]

theorem signedEval_mem {Γ : Finset (Term σ)} (P : SignedPoly σ F)
    (h : ∀ e ∈ P.support, e.support ∈ Γ) : signedEval P ∈ space F Γ := by
  have hexpand : signedEval P = ∑ e ∈ P.support, signedEval (monomial e (P.coeff e)) := by
    funext x
    rw [Finset.sum_apply]
    unfold signedEval
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hexpand]
  refine Submodule.sum_mem _ fun e he => ?_
  rw [signedEval_monomial]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.support,h e he,rfl⟩)

private theorem literal_low (F : Type) [Field F] (l : σ × Bool) :
    lit F l ∈ Low σ F 1 := by
  rcases l with ⟨z,_|_⟩
  · exact ⟨1 - X z, (totalDegree_sub _ _).trans (by simp),
      by funext x; simp [booleanEval, lit, bit]⟩
  · exact ⟨X z, by simp, by funext x; simp [booleanEval, lit, bit]⟩

private theorem signedEval_complement (F : Type) [Field F] (z : σ) :
    signedEval (F := F) (X (z,true) + X (z,false) - 1) = 0 := by
  funext x
  cases hx : x z <;> simp [signedEval, lit, bit, hx]

private theorem signedEval_boolean (F : Type) [Field F] (l : σ × Bool) :
    signedEval (F := F) (X l ^ 2 - X l) = 0 := by
  funext x
  cases h : l.2 <;> cases hx : x l.1 <;> simp [signedEval, lit, bit, h, hx]

private theorem signedEval_linear (P Q : SignedPoly σ F) (c d : F) :
    signedEval (c • P + d • Q) = c • signedEval P + d • signedEval Q := by
  funext x
  simp [signedEval, smul_eq_C_mul]

private theorem signedEval_times (P : SignedPoly σ F) (l : σ × Bool) :
    signedEval (P * X l) = signedEval P * lit F l := by
  funext x
  simp [signedEval]

namespace PCR

theorem operand_mem (π : PCR A n) {Γ : Finset (Term σ)} (hΓ : π.used ⊆ Γ)
    {j : Fin n} (hj : j ∈ π.operands) : signedEval (π.line j) ∈ space F Γ := by
  exact signedEval_mem _ fun e he => hΓ ((π.mem_used _).mpr ⟨j,hj,e,he,rfl⟩)

/-- Each node is simulated at its own Boolean function. Only the multiplication
case uses the support condition. -/
theorem derives_line (π : PCR A n) {Γ : Finset (Term σ)} (hΓ : π.used ⊆ Γ)
    (i : Fin n) : Derives A Γ (signedEval (π.line i)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    cases hs : π.rule i with
    | input p hp he =>
      rw [he]
      exact .input hp
    | vanish he =>
      rw [he]
      exact .zero
    | complement z he =>
      rw [he, signedEval_complement]
      exact .zero
    | boolean l he =>
      rw [he, signedEval_boolean]
      exact .zero
    | linear j k hj hk c d he =>
      rw [he, signedEval_linear]
      exact .add (.smul c (ih j hj)) (.smul d (ih k hk))
    | times j hj l he =>
      have hm := (π.mem_operands j).mpr ⟨i,hj,l,he,hs⟩
      rw [he, signedEval_times]
      exact .mul (ih j hj) (π.operand_mem hΓ hm) (.inl (literal_low F l))

theorem derives_of_subset (π : PCR A n) {Γ : Finset (Term σ)} (hΓ : π.used ⊆ Γ) :
    Derives A Γ 1 := by
  obtain ⟨i,hi⟩ := π.root
  have h := π.derives_line hΓ i
  rw [hi, show signedEval (1 : SignedPoly σ F) = 1 by funext x; simp [signedEval]] at h
  exact h

theorem derives (π : PCR A n) : Derives A π.used 1 :=
  π.derives_of_subset (Subset.refl _)

theorem derives_all (π : PCR A n) : Derives A π.terms 1 :=
  π.derives_of_subset π.used_subset

end PCR

section Inputs

/-! ## Standard input polynomials

These maps exhibit particular inputs admitted by the first rule. They
use products of formal variables for clause falsity, so no expansion in
the original variables is charged to the PCR proof.
-/

/-- An ordinary polynomial can also use just the positive copies. -/
theorem signedEval_positive (P : MvPolynomial σ F) :
    signedEval (rename (fun z => (z,true)) P) = booleanEval P := by
  funext x
  simp [signedEval, eval_rename, booleanEval, Function.comp_def, lit, bit]

/-- A clause is a disjunction of literals of the form x(z) = b.
Its falsity monomial uses the formal variable for the opposite bit. -/
def signedClause (F : Type) [Field F] (C : Finset (σ × Bool)) : SignedPoly σ F :=
  ∏ l ∈ C, X (l.1,!l.2)

def clausePolynomial (F : Type) [Field F] (C : Finset (σ × Bool)) : MvPolynomial σ F :=
  ∏ l ∈ C, if l.2 then 1 - X l.1 else X l.1

theorem signedClause_card (F : Type) [Field F] (C : Finset (σ × Bool)) :
    (signedClause F C).support.card = 1 := by
  rw [signedClause]
  simp only [X, ← monomial_sum_one]
  simp [support_monomial]

theorem subst_signedClause (F : Type) [Field F] (C : Finset (σ × Bool)) :
    bind₁ (literalPolynomial F) (signedClause F C) = clausePolynomial F C := by
  rw [signedClause, map_prod, clausePolynomial]
  refine prod_congr rfl fun l _ => ?_
  cases l.2 <;> simp [literalPolynomial]

theorem signedEval_clause (F : Type) [Field F] (C : Finset (σ × Bool)) :
    signedEval (signedClause F C) = booleanEval (clausePolynomial F C) := by
  rw [signedEval_subst, subst_signedClause]

theorem signedEval_clause_value (F : Type) [Field F] (C : Finset (σ × Bool)) (x : Point σ) :
    signedEval (signedClause F C) x = if ∃ l ∈ C, x l.1 = l.2 then 0 else 1 := by
  rw [signedEval, signedClause, map_prod]
  split
  next h =>
    obtain ⟨l,hl,he⟩ := h
    refine prod_eq_zero hl ?_
    cases hb : l.2 <;> simp [lit, bit, he, hb]
  next h =>
    refine prod_eq_one fun l hl => ?_
    have hn : x l.1 ≠ l.2 := fun he => h ⟨l,hl,he⟩
    cases hb : l.2 <;> cases hx : x l.1 <;> simp [lit, bit, hb, hx] at hn ⊢

/-- A standard signed clause is directly admissible as an input line. -/
def PCRStep.clause {line : Fin n → SignedPoly σ F} {i : Fin n}
    (C : Finset (σ × Bool)) (hp : clausePolynomial F C ∈ A)
    (he : line i = signedClause F C) : PCRStep A line i :=
  .input _ hp (by rw [he, signedEval_clause])

variable {ι α : Type} [Fintype α]

/-- A formal monomial testing the given bits on a block. -/
def signedBlock (F : Type) [Field F] (z : α → σ) (x : α → Bool) : SignedPoly σ F :=
  ∏ b, X (z b,x b)

theorem subst_signedBlock (F : Type) [Field F] (z : α → σ) (x : α → Bool) :
    bind₁ (literalPolynomial F) (signedBlock F z x) =
      ∏ b, if x b then X (z b) else 1 - X (z b) := by
  rw [signedBlock, map_prod]
  refine prod_congr rfl fun b _ => ?_
  rw [bind₁_X_right]
  rfl

/-- The ordinary clique input for a forbidden pair of labels. -/
def signedForbid (F : Type) [Field F] (i j : ι) (x y : α → Bool) :
    SignedPoly (ι × α) F :=
  signedBlock F (fun b => (i,b)) x * signedBlock F (fun b => (j,b)) y

theorem signedForbid_card (F : Type) [Field F] (i j : ι) (x y : α → Bool) :
    (signedForbid F i j x y).support.card = 1 := by
  simp only [signedForbid, signedBlock, X, ← monomial_sum_one, monomial_mul_monomial]
  simp [support_monomial]

theorem subst_signedForbid (F : Type) [Field F] (i j : ι) (x y : α → Bool) :
    bind₁ (literalPolynomial F) (signedForbid F i j x y) = forbid i j x y := by
  rw [signedForbid, map_mul, subst_signedBlock, subst_signedBlock]
  rfl

theorem signedEval_forbid (F : Type) [Field F] (i j : ι) (x y : α → Bool) :
    signedEval (signedForbid F i j x y) = booleanEval (forbid i j x y) := by
  rw [signedEval_subst, subst_signedForbid]

def PCRStep.forbiddenPair {B : Set (MvPolynomial (ι × α) F)}
    {line : Fin n → SignedPoly (ι × α) F} {t : Fin n}
    (i j : ι) (x y : α → Bool) (hp : forbid i j x y ∈ B)
    (he : line t = signedForbid F i j x y) : PCRStep B line t :=
  .input _ hp (by rw [he, signedEval_forbid])

/-- A collision needs no selector factor. A distinct pair is forbidden
precisely when the selector equals the opposite of the adjacency bit. -/
def signedRamseyInput (F : Type) [Field F] (g : BitsGraph (α → Bool))
    (i j : ι) (x y : α → Bool) : SignedPoly (Var ι α) F :=
  signedBlock F (fun b => some (i,b)) x * signedBlock F (fun b => some (j,b)) y *
    (if x = y then 1 else X (none,!(edge g x y)))

theorem signedRamseyInput_card (F : Type) [Field F] (g : BitsGraph (α → Bool))
    (i j : ι) (x y : α → Bool) : (signedRamseyInput F g i j x y).support.card = 1 := by
  simp only [signedRamseyInput, signedBlock, X, ← monomial_sum_one, monomial_mul_monomial]
  split <;> simp [monomial_mul_monomial, support_monomial]

theorem subst_signedRamseyInput (F : Type) [Field F] (g : BitsGraph (α → Bool))
    (i j : ι) (x y : α → Bool) :
    bind₁ (literalPolynomial F) (signedRamseyInput F g i j x y) = ramseyInput g i j x y := by
  rw [signedRamseyInput, map_mul, map_mul, subst_signedBlock, subst_signedBlock, ramseyInput]
  congr 1
  by_cases h : x = y
  · simp [selector, h]
  · cases he : edge g x y <;> simp [selector, literalPolynomial, h, he]

theorem signedEval_ramseyInput (F : Type) [Field F] (g : BitsGraph (α → Bool))
    (i j : ι) (x y : α → Bool) :
    signedEval (signedRamseyInput F g i j x y) = booleanEval (ramseyInput g i j x y) := by
  rw [signedEval_subst, subst_signedRamseyInput]

/-- In particular the unexpanded Ramsey monomial is a valid PCR input. -/
def PCRStep.ramsey {g : BitsGraph (α → Bool)} {line : Fin n → SignedPoly (Var ι α) F}
    {t : Fin n} (i j : ι) (hij : i ≠ j) (x y : α → Bool)
    (he : line t = signedRamseyInput F g i j x y) :
    PCRStep (ramseyInputs ι F g) line t :=
  .input (ramseyInput g i j x y) ⟨i,j,hij,x,y,rfl⟩ (by rw [he, signedEval_ramseyInput])

end Inputs
end Ramsey.Sparse
