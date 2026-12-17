module
public import Mathlib

/-! # Ramsey graphs with many maximum cliques and simultaneous interpolation -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Ramsey.Guards

abbrev Addr (h : ℕ) := Fin h → ZMod 2
abbrev Space (h : ℕ) := Fin (2^(3*h/4))

structure Device (h q : ℕ) where
  G : SimpleGraph (Space h)
  u : Space h → Addr h
  z : Space h → Addr q
  indep : ∀ S : Finset (Space h), G.IsIndepSet ↑S → S.card < 5*h
  basis : ∀ S : Finset (Space h), G.IsClique ↑S → LinearIndependent (ZMod 2) (fun i : S => u i)
  realize : ∀ A : Fin q → Addr h, ∃ S : Finset (Space h), S.card = h ∧
    G.IsClique ↑S ∧ ∀ i ∈ S, ∀ j : Fin q, z i j = dotProduct (A j) (u i)

def GuardGoal : Prop :=
  ∀ᶠ h : ℕ in atTop, ∀ q : ℕ, q ≤ h / 8 → Nonempty (Device h q)

def ManyGoal : Prop :=
  ∀ᶠ h : ℕ in atTop, ∃ G : SimpleGraph (Space h),
    (∀ S : Finset (Space h), G.IsIndepSet ↑S → S.card < 5*h) ∧
    (∀ S : Finset (Space h), G.IsClique ↑S → S.card ≤ h) ∧
    2^(h*(h/8)) ≤ (univ.filter fun S : Finset (Space h) =>
      S.card = h ∧ G.IsClique ↑S).card

end Ramsey.Guards
