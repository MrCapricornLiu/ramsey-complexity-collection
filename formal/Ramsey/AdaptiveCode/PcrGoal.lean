module
public import Ramsey.AdaptiveCode.Polynomial

/-! # Formal PCR with a common set of charged monomials -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.AdaptiveCode

/-- The Boolean label is true for a point indicator and false for its complement. -/
def pcrFeatures (ι V F : Type) [Field F] : ι → V × Bool → V → F :=
  fun _ l x => if l.2 then (if x = l.1 then 1 else 0) else 1 - (if x = l.1 then 1 else 0)

/-- Formal exponents retain arbitrary multiplicities of both signs. -/
abbrev PcrExp (ι V : Type) := (ι × V × Bool) →₀ ℕ

variable {ι V F : Type} [Field F]

/-- Distinct points excluded by the negative literals in row i. -/
def negSites (c : PcrExp ι V) (i : ι) : Finset V :=
  ((c.curry i).support.filter fun l => l.2 = false).image Prod.fst

def big (e : ℕ) (c : PcrExp ι V) (i : ι) : Prop :=
  (¬ ∃ v, (v,true) ∈ (c.curry i).support) ∧ e + 1 ≤ (negSites c i).card

def pcrDict (F : Type) [Field F] (C : Finset (PcrExp ι V)) (c : C) : ι → V → F :=
  rowFactors (pcrFeatures ι V F) c.val

/-- A multiplication charges every formal monomial of the old line.
Inputs and linear combinations have no support restriction. -/
inductive Pcr (K : Family ι V) (C : Finset (PcrExp ι V)) :
    MvPolynomial (ι × V × Bool) F → Prop
  | input {f} : Initial K (read (pcrFeatures ι V F) f) → Pcr K C f
  | linear {f g} (a b : F) : Pcr K C f → Pcr K C g → Pcr K C (a • f + b • g)
  | times {f} (i : ι) (l : V × Bool) :
      Pcr K C f → f.support ⊆ C → Pcr K C (X (i,l) * f)

def PcrRefutation (F : Type) [Field F] (K : Family ι V) (C : Finset (PcrExp ι V)) : Prop :=
  Pcr K C (1 : MvPolynomial (ι × V × Bool) F)

def PcrGoal : Prop :=
  ∀ {ι V F : Type} [Fintype ι] [Field F] (K : Family ι V) (C : Finset (PcrExp ι V))
    (e t : ℕ), 1 ≤ e → (∀ c ∈ C, #{i | big e c i} < t) →
    (∀ c : C, Approx (fun _ : ι => Submodule.span F ({1} : Set (V → F))) e t (pcrDict F C c)) ∧
    (PcrRefutation F K C → Derive K (pcrDict F C) 1)

end Ramsey.AdaptiveCode
