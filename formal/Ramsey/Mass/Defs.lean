module
public import Ramsey.FirstMoment

@[expose] public section

/-! # Weighted completions of partially deleted binary constraints

An entry of a table H is always allowed if it is true. For every mask D
of forbidden entries disjoint from H we will add mass to its complement.
The resulting weights preserve the mass of arbitrary bounded column tests
on average over rows. -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

abbrev Rect (V : Type) := (V → Bool) × (V → Bool)

variable {V I : Type}

def sign (b : Bool) : ℝ := if b then 1 else -1

def rect (u : Rect V) (x y : V) : ℝ :=
  if u.2 y then sign (u.1 x) else 0

def Box (f : V → ℝ) (B : ℝ) : Prop :=
  ∀ y, 0 ≤ f y ∧ f y ≤ B

variable [Fintype V]

/-- Only a finite family of sums of signed rectangles needs to be tested.
Positive parts are taken before pairing with the signs of the random graph. -/
def Pseudo (H : V → V → Prop) (δ : ℝ) (T : ℕ) : Prop :=
  ∀ u : Fin T → Rect V,
    -(δ/4 * T) ≤ 𝔼 x, 𝔼 y, (2 * flag (H x y) - 1) * max (∑ i, rect (u i) x y) 0

def Cut (W : V → V → ℝ) (δ : ℝ) : Prop :=
  ∀ (B : ℝ), 0 ≤ B → ∀ f : V → ℝ, Box f B →
    (𝔼 x, |𝔼 y, f y * (W x y - 1)|) ≤ B*δ

structure Patch (D : V → V → Prop) (δ : ℝ) where
  W : V → V → ℝ
  R : V → V → ℝ
  lo : ∀ x y, 0 ≤ R x y
  hi : ∀ x y, R x y ≤ 1 - flag (D x y)
  eqn : ∀ x y, W x y = 1 - flag (D x y) + R x y
  cut : Cut W δ

def Correctable (H : V → V → Prop) (δ : ℝ) : Prop :=
  ∀ D : V → V → Prop, (∀ x y, D x y → ¬H x y) → Nonempty (Patch D δ)

variable {δ : ℝ} {D : I → I → V → V → Prop}

abbrev Table (D : I → I → V → V → Prop) (δ : ℝ) :=
  ∀ i j, Patch (D i j) δ

def rate (A : Table D δ) (i j : I) (y : V) : ℝ :=
  𝔼 x, (A i j).R x y

/-- At any stage pick a position preceding the others still unassigned.
Ties among positions of the same priority are harmless. -/
structure Plan [Fintype I] (A : Table D δ) (K : ℝ) where
  before : I → I → Prop
  live : I → V → Prop
  mass : ∀ j, 3/4 ≤ 𝔼 y, flag (live j y)
  first : ∀ S : Finset I, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S.erase i, before i j
  limit : ∀ j y, live j y →
    Real.exp (4 * ∑ i, if before i j then rate A i j y else 0) ≤ K

end Ramsey.Mass
