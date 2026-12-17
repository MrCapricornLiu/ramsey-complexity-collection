module
public import Ramsey.Slice.Force

/-! # Sharpness for the restricted row-column tests

Only rows encoded by a common label and columns forming a clique
are tested. This is not a certificate for all tuples of a graph.
The coefficient can depend on the column label, but the common
label affects the sum only through mismatches in a single row.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Shift
open Slice
open Parity (K)

variable {I J X : Type} [Fintype I] [Fintype J]

def term (C : X → I → Bool) (f : J → I → X → K)
    (x : X) (j : J) (z : X) : K :=
  ∑ i, if C x i = C z i then 0 else f j i z

def Detects {D : Type} (C : X → I → Bool) (f : D → J → I → X → K)
    (P : (J → X) → Prop) : Prop :=
  ∀ x z, P z → ((∀ u, ∑ j, term C (f u) x j (z j) = 0) ↔ ∀ j, z j = x)

def lengths (C : X → I → Bool) (P : (J → X) → Prop) : Set ℕ :=
  {d | ∃ f : Fin d → J → I → X → K, Detects C f P}

def Upper : Prop :=
  ∀ (I J X : Type) [Fintype I] [Fintype J] (C : X → I → Bool), Injective C →
    1 ≤ Fintype.card J →
    ∃ d ∈ lengths C (fun _ : J → X => True),
      d ≤ 32 * Fintype.card J * (Fintype.card I / (Nat.log 2 (Fintype.card J) / 3 + 1) + 1)

def Goal : Prop :=
  ∀ m : ℕ, 2^24 ≤ m →
    ∀ (I J X A : Type) [Fintype I] [Fintype J] [Fintype X] [Fintype A]
      (C : X → I → Bool) (E : Rel (J × X)) (p : J → A → X → K),
    Fintype.card I ≤ 3*m → Fintype.card J = scale m →
    Fintype.card X = 2^(64*scale m) → Fintype.card A ≤ 1026*scale m →
    Injective C → (∀ x, Accept E (fun _ => x)) →
    (∀ ⦃u v⦄, E u v → E v u) → LinearLinks E p →
    ∃ d, IsLeast (lengths C (Accept E)) d ∧
      m^2 < 2^36*(Nat.log 2 m+1)*d ∧ (Nat.log 2 m+1)*d ≤ m^2

end Ramsey.Shift
