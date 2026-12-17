module
public import Ramsey.Boundary.Clusters

/-! # Expansion from the variable sets of the actual polynomials

Every original clause has a polynomial with the correct Boolean zero set.
Its nonzero values may depend on variables outside the clause. Incidence
counts every variable that occurs in the formal polynomial. For a boundary
group one substitutes Boolean constants throughout the group. The required
polynomial identities are tested only on Boolean assignments.
-/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset
namespace Ramsey.Boundary
variable {m : ℕ} {G : SimpleGraph (Vertex m)}
  {α β F : Type} [Fintype β] [Field F]

abbrev Equations (m : ℕ) (F : Type) [Field F] :=
  Clause m → MvPolynomial (Variable m) F

def values (P : Equations m F) (C : Clause m) : Assignment m → F :=
  booleanEval (P C)

namespace Clusters
variable (A : Clusters G α β) (P : Equations m F)

def incident (u : α) (v : β) : Prop :=
  ∃ C ∈ A.left u, ∃ z ∈ A.V v, z ∈ (P C).vars

def uniquePoly (S : Finset α) (u : α) (v : β) : Prop :=
  u ∈ S ∧ A.incident P u v ∧ ∀ u' ∈ S, A.incident P u' v → u' = u

def outerPoly (S : Finset α) : Finset β :=
  univ.filter fun v => ∃ u, A.uniquePoly P S u v

def expandsPoly (s : ℕ) (c : ℝ) : Prop :=
  ∀ S : Finset α, S.Nonempty → S.card ≤ s → c * S.card ≤ (A.outerPoly P S).card

def respectsPoly : Prop :=
  (∃ a, ∀ C ∈ A.Q, values P C a = 0) ∧
  ∀ S u v, A.uniquePoly P S u v → ∃ a : Assignment m,
    (∀ C ∈ A.left u, ∀ b, values P C (put (A.V v) a b) = 0) ∧
    (∀ C ∈ A.Q, (∀ b, values P C (put (A.V v) a b) = 0) ∨
                (∀ b, values P C (put (A.V v) a b) = values P C b))

end Clusters

def IncidenceGoal : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Vertex m)) (α β F : Type)
    [Fintype α] [Fintype β] [Field F] (A : Clusters G α β)
    (P : Equations m F) (s d : ℕ) (c : ℝ),
    1 ≤ m → Unsat G → Represents G (values P) → A.respectsPoly P →
    1 ≤ s → 0 < c → A.expandsPoly P s c →
    (∀ C, IsInput G C → (P C).totalDegree ≤ d) →
      (∀ u v, A.incident P u v ↔ A.touches u v) ∧
      c*s/2 ≤ 2*(m:ℝ)+1 ∧ 2*m+1 ≤ d ∧ c*s/2-1 < d

end Ramsey.Boundary
