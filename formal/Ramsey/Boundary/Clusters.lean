module
public import Ramsey.Boundary.Apply
public import Ramsey.CodeBounds

/-! # Direct clustering of the binary Ramsey clause equations

Each input equation has exactly the satisfying assignments of its clause
as zeros. Background equations have a common zero. For every boundary
variable group there is a substitution on that group killing the whole
unique neighboring cluster. Every background equation must be killed
or left unchanged as a function. Variable groups are disjoint. There
is no requirement on isolated variable groups. We allow missing variables.

We compare the expansion threshold at any positive integral scale with
the degree needed for the input equations themselves.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset BinaryRamsey
namespace Ramsey.Boundary

variable {m : ℕ} {G : SimpleGraph (Vertex m)} {α β F : Type} [Fintype β] [Field F]

def put (V : Finset (Variable m)) (a b : Assignment m) : Assignment m :=
  fun z => if z ∈ V then a z else b z

structure Clusters (G : SimpleGraph (Vertex m)) (α β : Type) [Fintype β] where
  left : α → Finset (Clause m)
  Q : Finset (Clause m)
  V : β → Finset (Variable m)
  inhabited : ∀ u, (left u).Nonempty
  cover : ∀ C, IsInput G C ↔ C ∈ Q ∨ ∃ u, C ∈ left u
  overlap : ∀ z, (univ.filter fun v => z ∈ V v).card ≤ 1

namespace Clusters
variable (A : Clusters G α β)

def touches (u : α) (v : β) : Prop :=
  ∃ C ∈ A.left u, Hits (A.V v) C

def unique (S : Finset α) (u : α) (v : β) : Prop :=
  u ∈ S ∧ A.touches u v ∧ ∀ u' ∈ S, A.touches u' v → u' = u

def outer (S : Finset α) : Finset β :=
  univ.filter fun v => ∃ u, A.unique S u v

def expands (s : ℕ) (c : ℝ) : Prop :=
  ∀ S : Finset α, S.Nonempty → S.card ≤ s → c * S.card ≤ (A.outer S).card

def respectful (f : Clause m → Assignment m → F) : Prop :=
  (∃ a, ∀ C ∈ A.Q, f C a = 0) ∧
  ∀ S u v, A.unique S u v → ∃ a,
    (∀ C ∈ A.left u, ∀ b, f C (put (A.V v) a b) = 0) ∧
    (∀ C ∈ A.Q, (∀ b, f C (put (A.V v) a b) = 0) ∨
                (∀ b, f C (put (A.V v) a b) = f C b))

end Clusters

def Represents (G : SimpleGraph (Vertex m)) (f : Clause m → Assignment m → F) : Prop :=
  ∀ C, IsInput G C → ∀ a, f C a = 0 ↔ Sat a C

def ClusterGoal : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Vertex m)) (α β F : Type)
    [Fintype α] [Fintype β] [Field F] (A : Clusters G α β)
    (f : Clause m → Assignment m → F) (s d : ℕ) (c : ℝ),
    1 ≤ m → Unsat G → Represents G f → A.respectful f →
    1 ≤ s → 0 < c → A.expands s c → (∀ C, IsInput G C → f C ∈ rm F d) →
      c*s/2 ≤ 2*(m:ℝ)+1 ∧ 2*m+1 ≤ d ∧ c*s/2-1 < d

end Ramsey.Boundary
