module
public import Ramsey.Rank

/-! # A common multiplier for a filtered algebra of functions -/
@[expose] public section
noncomputable section
open Module Finset
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {Ω F : Type} [Field F]

/-- One step of the filtration may represent a fixed number of scalar features. -/
structure Filtration (F Ω : Type) [Field F] where
  V : ℕ → Submodule F (Ω → F)
  mono : Monotone V
  one : (1 : Ω → F) ∈ V 0
  mul : ∀ {a b : ℕ} {f g : Ω → F}, f ∈ V a → g ∈ V b → f*g ∈ V (a+b)

def weight (t : ℕ) (z : ℝ) (D : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (t+1), z^j * D j

def Filtration.mass (L : Filtration F Ω) (t : ℕ) (z : ℝ) :=
  weight t z (fun j => finrank F (L.V j))

def Filtration.live (L : Filtration F Ω) (I : Submodule F (Ω → F)) (t : ℕ) (z : ℝ) :=
  weight t z (fun j => qr (L.V j) I)

def Filtration.Stable (L : Filtration F Ω) (I : Submodule F (Ω → F)) (D : ℕ) : Prop :=
  ∀ {a b : ℕ} {f g : Ω → F}, f ∈ L.V a → g ∈ L.V b → f ∈ I → a+b ≤ D → f*g ∈ I

def atom (A : Submodule F (Ω → F)) : Ω → F :=
  fun x => if ∀ f ∈ A, f x = 0 then 1 else 0

/-- Lines are arbitrary linear combinations of a common list of atoms.
Each step is judged by its nonzero support alone. -/
structure SumDerivation (L : Filtration F Ω) (Input : Set Ω → Prop) (s n : ℕ) where
  family : Fin s → Submodule F (Ω → F)
  bound : ∀ i, family i ≤ L.V 1
  line : Fin n → Ω → F
  shape : ∀ i, line i ∈ Submodule.span F (Set.range fun j => atom (family j))
  rule : ∀ i, Input {x | line i x ≠ 0} ∨
    ∃ j k, j < i ∧ k < i ∧ ∀ x, line i x ≠ 0 → line j x ≠ 0 ∨ line k x ≠ 0
  root : ∃ i, line i = 1

def WeightedGoal : Prop :=
  ∀ {Ω F : Type} [Fintype Ω] [Nonempty Ω] [Field F] [Fintype F]
    (L : Filtration F Ω) (I : Submodule F (Ω → F)) {Input : Set Ω → Prop}
    {s n t : ℕ} {z : ℝ}, 0 < z → z ≤ 1/4 →
    z^t * (Fintype.card Ω : ℝ) ≤ Real.exp (-(z*t)/2) →
    L.mass t z / 2 ≤ L.live I t z →
    L.Stable I (2 * (Fintype.card F * (Fintype.card F * t))) →
    (∀ S, Input S → ∀ f ∈ L.V (Fintype.card F * t), (∀ x, f x ≠ 0 → x ∈ S) → f ∈ I) →
    SumDerivation L Input s n → Real.exp (z*t/2) ≤ 4 * (s : ℝ)

end Ramsey.AdaptiveCode
