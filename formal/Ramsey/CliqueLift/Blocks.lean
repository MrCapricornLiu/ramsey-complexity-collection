module
public import Ramsey.CliqueLift.Stage

/-! # Blocks and the two possible roles of a colour -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueLift

variable {V : Type} {k q p B j D : ℕ} {U : Finset (Fin k)}

/-- Each block comes with its set of still eligible colours. -/
structure Blocks (k q p B j D : ℕ) (U : Finset (Fin k)) (V : Type) where
  active : Fin D → Finset (Fin k)
  sub : ∀ i, active i ⊆ U
  child : ∀ i, Stage k q p B j (active i) V

variable (A : Blocks k q p B j D U V)

/-- A cross edge always has one active endpoint and one passive endpoint.
Fixing the passive endpoint forces the fine label on the active side. -/
structure Between (i l : Fin D) where
  edge : V → V → Fin k
  opposite : ∀ x y, edge x y ∈ A.active i \ A.active l ∨ edge x y ∈ A.active l \ A.active i
  left : ∀ c ∈ A.active i, ∀ x z y, edge x y = c → edge z y = c →
    (A.child i).label c x = (A.child i).label c z
  right : ∀ c ∈ A.active l, ∀ y z x, edge x y = c → edge x z = c →
    (A.child l).label c y = (A.child l).label c z

variable {A} {i l : Fin D}

def Between.flip (X : Between A i l) : Between A l i where
  edge x y := X.edge y x
  opposite x y := (X.opposite y x).symm
  left := X.right
  right := X.left

/-- Symmetric global edge choices, including the old edges inside each block. -/
structure Glue (A : Blocks k q p B j D U V) where
  edge : Fin D × V → Fin D × V → Fin k
  symm : ∀ x y, edge x y = edge y x
  inside : ∀ i x y, edge (i,x) (i,y) = (A.child i).edge x y
  opposite : ∀ x y, x.1 ≠ y.1 →
    edge x y ∈ A.active x.1 \ A.active y.1 ∨ edge x y ∈ A.active y.1 \ A.active x.1
  pin : ∀ c x z y, c ∈ A.active x.1 → x.1 = z.1 → x.1 ≠ y.1 →
    edge x y = c → edge z y = c →
    (A.child x.1).label c x.2 = (A.child z.1).label c z.2

/-- For each unordered pair use the choice made in increasing index order. -/
theorem assemble (h : ∀ i l, i ≠ l → Nonempty (Between A i l)) :
    Nonempty (Glue A) := by
  let F (i l) (hne : i ≠ l) := Classical.choice (h i l hne)
  let C (i l) (hne : i ≠ l) : Between A i l :=
    if i < l then F i l hne else (F l i hne.symm).flip
  have cs (i l) (hne : i ≠ l) (x y : V) : (C i l hne).edge x y = (C l i hne.symm).edge y x := by
    rcases lt_or_gt_of_ne hne with u|u <;> simp [C,u,u.not_gt,Between.flip]
  let e (x y : Fin D × V) :=
    if h : x.1 = y.1 then (A.child x.1).edge x.2 y.2 else (C x.1 y.1 h).edge x.2 y.2
  refine ⟨⟨e,?_,?_,?_,?_⟩⟩
  · rintro ⟨i,x⟩ ⟨l,y⟩
    by_cases he : i = l
    · subst l
      simpa [e] using (A.child i).symm x y
    simpa [e,he,Ne.symm he] using cs i l he x y
  · intro i x y
    simp [e]
  · intro x y he
    simpa [e,he] using (C x.1 y.1 he).opposite x.2 y.2
  rintro c ⟨i,x⟩ ⟨z,w⟩ ⟨l,y⟩ hc he hne
  change i = z at he
  change i ≠ l at hne
  subst z
  simpa [e,hne] using (C i l hne).left c hc x w y

end Ramsey.CliqueLift
