module
public import Ramsey.FieldSemantic
public import Ramsey.Semantics

@[expose] public section

/-! # Semantic resolution over low-degree equations
The assignments used by semantic implication are Boolean. All equations in
a clause live over the same field. The field need not be prime. -/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey

variable {σ ι β F : Type} [Field F] {a n : ℕ}

/-- A line is the disjunction of equations p = 0. -/
def falsifies (L : Finset (MvPolynomial σ F)) (x : σ → Bool) : Prop :=
  ∀ p ∈ L, booleanEval p x ≠ 0

/-- n nodes, arbitrary width, at most two premises. An initial line
may weaken a single input (given as a falsity indicator), and the last
contradiction need only be semantically false. -/
structure ResPC (A : Set (MvPolynomial σ F)) (a n : ℕ) where
  line : Fin n → Finset (MvPolynomial σ F)
  bound : ∀ i, ∀ p ∈ line i, p.totalDegree ≤ a
  rule : ∀ i, (∃ p ∈ A, ∀ x, falsifies (line i) x → booleanEval p x = 1) ∨
    ∃ j k, j < i ∧ k < i ∧ ∀ x, falsifies (line i) x →
      falsifies (line j) x ∨ falsifies (line k) x
  root : ∃ i, ∀ x, falsifies (line i) x

namespace Blocks

variable (φ : σ → MvPolynomial (ι × β) F)

def restricted (φ : σ → MvPolynomial (ι × β) F) (x : Cube ι β) : σ → Bool :=
  fun z => decide (peval (φ z) x = 1)

def SimplePin (φ : σ → MvPolynomial (ι × β) F) : Prop :=
  ∀ z, φ z = 0 ∨ φ z = 1 ∨ ∃ w, φ z = X w

variable {φ}

theorem eval_pin (hφ : SimplePin φ) (p : MvPolynomial σ F) (x : Cube ι β) :
    booleanEval p (restricted φ x) = peval (bind₁ φ p) x := by
  let ev := fun z : ι × β => if x z.1 z.2 then (1:F) else 0
  have he : (fun z => if restricted φ x z then (1:F) else 0) =
      fun z => aeval ev (φ z) := by
    funext z
    rcases hφ z with h | h | ⟨w,h⟩
    · simp [restricted,h,peval]
    · simp [restricted,h,peval]
    · cases hx : x w.1 w.2 <;> simp [restricted,h,peval,ev,hx]
  change aeval (fun z => if restricted φ x z then (1:F) else 0) p =
    aeval ev (bind₁ φ p)
  rw [he,aeval_bind₁]

def starts (φ : σ → MvPolynomial (ι × β) F) (A : Set (MvPolynomial σ F))
    (L : Set (Cube ι β)) : Prop :=
  ∃ p ∈ A, ∀ x ∈ L, peval (bind₁ φ p) x = 1

variable [Fintype F]

def spaceOf (φ : σ → MvPolynomial (ι × β) F) (L : Finset (MvPolynomial σ F)) :
    Space ι β F :=
  Submodule.span F {g | ∃ p ∈ L, g = test (peval (bind₁ φ p))}

theorem space_bound (hφ : SimplePin φ) {L : Finset (MvPolynomial σ F)}
    (hL : ∀ p ∈ L, p.totalDegree ≤ a) :
    spaceOf φ L ≤ layer ι β F ((Fintype.card F - 1)*a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  have hd : ∀ z, (φ z).totalDegree ≤ 1 := by
    intro z
    rcases hφ z with h | h | ⟨w,h⟩ <;> simp [h]
  exact Submodule.sub_mem _ one_layer (pow_layer
    (show peval (bind₁ φ p) ∈ layer ι β F a from
      ⟨_, (totalDegree_bind₁_le φ hd p).trans (hL p hp), rfl⟩) _)

theorem zero_space (hφ : SimplePin φ) (L : Finset (MvPolynomial σ F)) (x : Cube ι β) :
    (∀ g ∈ spaceOf φ L, g x = 0) ↔ falsifies L (restricted φ x) := by
  constructor
  · intro h p hp
    rw [eval_pin hφ]
    intro hz
    have eq := h _ (Submodule.subset_span
      (show test (peval (bind₁ φ p)) ∈ {g | ∃ r ∈ L, g = test (peval (bind₁ φ r))}
        from ⟨p,hp,rfl⟩))
    exact one_ne_zero ((test_zero _ _ hz).symm.trans eq)
  · intro h g hg
    refine Submodule.span_induction (p:=fun y _ => y x = 0) ?_ rfl ?_ ?_ hg
    · rintro _ ⟨p,hp,rfl⟩
      apply test_nonzero
      rw [← eval_pin hφ]
      exact h p hp
    · intro u v _ _ hu hv
      simp [hu,hv]
    · intro c u _ hu
      simp [hu]

theorem ind_support (hφ : SimplePin φ) (L : Finset (MvPolynomial σ F)) (x : Cube ι β) :
    indicator (spaceOf φ L) x ≠ 0 ↔ falsifies L (restricted φ x) := by
  simp [indicator,zero_space hφ]

variable {A : Set (MvPolynomial σ F)}

/-- At most one indicator per line, even for unbounded clause width. -/
def translate (hφ : SimplePin φ) (π : ResPC A a n) :
    SumProof F (starts φ A) ((Fintype.card F - 1)*a) n n where
  atom i := spaceOf φ (π.line i)
  bound i := space_bound hφ (π.bound i)
  line i := indicator (spaceOf φ (π.line i))
  shape i := Submodule.subset_span ⟨i,rfl⟩
  rule i := by
    rcases π.rule i with ⟨p,hp,h⟩ | ⟨j,k,hj,hk,h⟩
    · refine .inl ⟨p,hp,?_⟩
      intro x hx
      rw [← eval_pin hφ]
      exact h _ ((ind_support hφ _ _).mp hx)
    · refine .inr ⟨j,k,hj,hk,?_⟩
      intro x hx
      exact (h _ ((ind_support hφ _ _).mp hx)).imp
        (ind_support hφ _ _).mpr (ind_support hφ _ _).mpr
  root := by
    obtain ⟨i,hi⟩ := π.root
    refine ⟨i,?_⟩
    funext x
    exact ite_eq_left ((zero_space hφ _ x).mpr (hi _))

end Blocks
end Ramsey
