module
public import Ramsey.Amplification

/-! # Prescribing the exceptional characteristics of a fixed prefix test

A complete multipartite graph loses only edges from a single vertex in
part j to part i. The remaining neighborhood there is A. The graph,
all labels, and A are chosen before quantifying over fields. Every
positive characteristic can be read via the cast of natural numbers.
The graph is deterministic and no unsatisfiability is required.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.Spectrum

def Determines {X F : Type} [Field F] (U : Submodule F (X → F)) (A : Set X) : Prop :=
  ∀ f ∈ U, (∀ x ∈ A, f x = 0) → f = 0

/-- A sufficient capacity for lists of integers given in binary. -/
def Fits (b l : ℕ) (D : Finset ℕ) : Prop :=
  ∃ g w s r h : ℕ, g+4*w ≤ b ∧ s+r = l ∧ 1 ≤ r ∧ 1 ≤ h ∧
    D.card ≤ g.choose s ∧ h+1 ≤ w.choose r ∧ ∀ d ∈ D, 0 < d ∧ d < 2^h

def SamplingGoal : Prop :=
  ∀ (b l : ℕ) (D : Finset ℕ), Fits b l D →
    ∃ A : Set (Vert b), ∀ (F : Type) [Field F],
      Determines (rm F l) A ↔ ∀ d ∈ D, (d:F) ≠ 0

variable {ι X : Type} [DecidableEq ι]

/-- Exactly one exceptional pair of parts. All vertices are active. -/
def Star (H : Family ι X) (i j : ι) (z : X) (A : Set X) : Prop :=
  ∀ S x, H.K S x ↔ (i ∈ S → j ∈ S → x j = z → x i ∈ A)

def GraphGoal : Prop :=
  ∀ (b l t : ℕ) (D : Finset ℕ), l < b → 2 ≤ t → Fits b l D →
    ∀ (ι : Type) [LinearOrder ι] (i j : ι), i < j →
      ∃ (A : Set (Vert b)) (a : Sample ι (Vert b) Unit),
        Star (sampled (alwaysOn ι) a) i j (fun _ => false) A ∧
        ∀ (F : Type) [Field F],
          (∀ S : Finset ι, S.card ≤ t →
            Regular (rm F l) (sampled (alwaysOn ι) a) S) ↔ ∀ d ∈ D, (d:F) ≠ 0

def PrefixGoal : Prop :=
  ∀ (m a b : ℕ) (D : Finset ℕ), 32 ≤ b → Fits b (b/32) D →
    ∀ (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a), Function.Injective p →
    ∀ i j : Positions m, i < j →
      ∃ (A : Set (Vert b)) (g : RG m),
        Star (sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) g))
          i j (fun _ => false) A ∧
        ∀ (F : Type) [Field F], Tested F e p g ↔ ∀ d ∈ D, (d:F) ≠ 0

end Ramsey.Spectrum
