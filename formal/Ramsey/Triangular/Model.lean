module
public import Ramsey.Guards.Independent

/-! # The ordered layers, cut deficits and independent resampling -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards Module

abbrev Lab (t r : ℕ) := Fin r → Cell (t-1) 0
abbrev Labels (I : Type) (t r : ℕ) := I → Lab t r

def two (x : ℝ) : ℝ := (2:ℝ) ^ x
def bits (t : ℕ) : ℝ := Nat.clog 2 t
def edges (k : ℕ) : ℝ := Nat.choose k 2

variable {I E : Type} {t r : ℕ}

/-- Hold the values on J and independently resample the remaining coordinates. -/
def pin (J : Finset I) (x y : I → E) (i : I) : E := if i ∈ J then x i else y i

def condAvg [Fintype I] [Fintype E] (J : Finset I) (x : I → E) (f : (I → E) → ℝ) : ℝ :=
  𝔼 y : I → E, f (pin J x y)

def row (x : Labels I t r) (l : Fin r) (i : I) := (x i l).u
def col (x : Labels I t r) (l : Fin r) (i : I) := (x i l).w

def nullity {h : ℕ} (v : I → Addr h) (S : Finset I) : ℕ :=
  S.card - finrank K (Submodule.span K (v '' (S : Set I)))

def g (x : Labels I t r) (S : Finset I) : ℕ :=
  ∑ l, (nullity (row x l) S + nullity (col x l) S)

def regular (x : Labels I t r) (S : Finset I) : Prop :=
  (∑ l, ((nullity (row x l) S)^2 + (nullity (col x l) S)^2)) ≤ 256*r*t

variable [LinearOrder I]

def free (x : Labels I t r) (S : Finset I) : Prop :=
  ∀ l, ∀ i ∈ S, ∀ j ∈ S, i < j → dotProduct (row x l i) (col x l j) = 1

def prefixes (S : Finset I) : Finset (Finset I) :=
  S.powerset.filter (fun P => ∀ i ∈ P, ∀ j ∈ S, j < i → j ∈ P)

def cut (x : Labels I t r) (S : Finset I) (l : Fin r) : ℕ :=
  (prefixes S).sup (fun P => nullity (row x l) P + nullity (col x l) (S \ P))

def Z (x : Labels I t r) (S : Finset I) : ℕ := ∑ l, cut x S l

def weight (S : Finset I) (x : Labels I t r) : ℝ :=
  mark (free x S ∧ regular x S) *
    two (r * edges t + (17/36 : ℝ) * (Z x S : ℝ)^2 / r)

end Ramsey.Triangular
