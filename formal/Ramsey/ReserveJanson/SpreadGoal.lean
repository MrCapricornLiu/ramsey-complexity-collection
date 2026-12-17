module
public import Ramsey.ReserveJanson.Goal

/-! # Seed mixtures and the bit sets of the reserved pairs

Positions use local labels. A common map sends each reserved position pair
and its two local labels to one bit. Each seed is a vector of L-ary entries.
The distributions on the good seeds are supported on compatible tuples.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {I X V B J : Type} {L : ℕ}

def edges (F : Finset (I × I)) (U : Finset I) : ℕ :=
  (F.filter fun p => p.1 ∈ U ∧ p.2 ∈ U).card

def Distinct (F : Finset (I × I)) (key : I × I → V → V → B) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, ∀ a b c d, key p a b = key q c d → p = q ∧ a = c ∧ b = d

def reserved [DecidableEq B] (F : Finset (I × I)) (key : I × I → V → V → B)
    (v : X → I → V) (x : X) : Finset B :=
  F.image fun p => key p (v x p.1) (v x p.2)

/-- The vertex buckets can be encoded in the bit map. Only injectivity on
the reserved position pairs and their local labels matters. -/
def SharedGoal : Prop :=
  ∀ (I X V B : Type) [Fintype I] [DecidableEq B] (F : Finset (I × I))
    (key : I × I → V → V → B) (v : X → I → V), Distinct F key →
    (∀ x, (reserved F key v x).card = F.card) ∧
    ∀ x y, (reserved F key v x ∩ reserved F key v y).card = edges F (agree v x y)

abbrev Seed (J : Type) (L : ℕ) := J → Fin L

def mix (G : Finset (Seed J L)) (w : Seed J L → X → ℝ) (x : X) : ℝ :=
  𝔼 z ∈ G, w z x

/-- A positive-mass tuple determines the seed entries at each position.
The entries determining the two ends of a reserved pair are disjoint. -/
structure Seeded [Fintype J] [DecidableEq J] [Fintype X]
    (F : Finset (I × I)) (v : X → I → V) (K : I → Finset J)
    (code : I → V → Seed J L) (G : Finset (Seed J L)) (w : Seed J L → X → ℝ) : Prop where
  alphabet : 0 < L
  many : Fintype.card (Seed J L) ≤ 2 * G.card
  disjoint : ∀ p ∈ F, Disjoint (K p.1) (K p.2)
  prob : ∀ z ∈ G, Distribution (w z)
  pins : ∀ z ∈ G, ∀ x, 0 < w z x → ∀ i, ∀ j ∈ K i, z j = code i (v x i) j

/-- Exact improvement for a pair under mixing over at least half the seeds. -/
def PairGoal : Prop :=
  ∀ (I X V J : Type) [DecidableEq I] [Fintype X] [Fintype J] [DecidableEq J]
    (L : ℕ) (F : Finset (I × I)) (v : X → I → V) (K : I → Finset J)
    (code : I → V → Seed J L) (G : Finset (Seed J L)) (w : Seed J L → X → ℝ),
    Seeded F v K code G w → Distribution (mix G w) ∧
    ∀ p ∈ F, ∀ x, ∀ H : ℝ, 0 ≤ H →
      (∀ z ∈ G, projection v (w z) {p.1, p.2} x ≤ H) →
      (L : ℝ) ^ ((K p.1).card + (K p.2).card) * projection v (mix G w) {p.1, p.2} x ≤
        2 * H

/-- The two bounds on the per-seed projections are (21). The domain size
lower bounds Q can be chosen uniformly over retained seeds. P lower bounds
the full size of a labelled position across its seed entries. -/
structure Caps [Fintype X] (F : Finset (I × I)) (v : X → I → V)
    (K : I → Finset J) (G : Finset (Seed J L)) (w : Seed J L → X → ℝ)
    (Q : I → ℝ) (s : ℕ) (P r T : ℝ) : Prop where
  cut : 2 ≤ s
  full : 0 < P
  ratio : 0 ≤ r
  tail : 0 ≤ T
  combined : ∀ i, P ≤ (L : ℝ) ^ (K i).card * Q i
  localSize : ∀ i, 2 ^ s ≤ r * Q i
  small : ∀ z ∈ G, ∀ U : Finset I, U.card ≤ s → ∀ x,
    projection v (w z) U x * (∏ i ∈ U, Q i) ≤ 3 * 2 ^ (U.card.choose 2)
  large : ∀ z ∈ G, ∀ U : Finset I, s < U.card → ∀ x,
    projection v (w z) U x * 2 ^ edges F U ≤ T

/-- Only the relevant range of sizes is charged at each projection. -/
def cap (s : ℕ) (P r T : ℝ) (j : ℕ) : ℝ :=
  if j < 2 then 0 else if j = 2 then 24 / P ^ 2 else if j ≤ s then 3 * r ^ j else T

def budget (k : ℕ) (P r T : ℝ) : ℝ :=
  (k : ℝ) ^ 2 * (24 / P ^ 2) + 6 * ((k : ℝ) * r) ^ 3 + 2 ^ k * T

/-- The three sizes of projection, followed by the full sum in (25). -/
def SpreadGoal : Prop :=
  ∀ (I X V J : Type) [Fintype I] [LinearOrder I] [Fintype X] [Fintype J] [DecidableEq J]
    (L : ℕ) (F : Finset (I × I)) (v : X → I → V) (K : I → Finset J)
    (code : I → V → Seed J L) (G : Finset (Seed J L)) (w : Seed J L → X → ℝ)
    (Q : I → ℝ) (s : ℕ) (P r T : ℝ), (∀ p ∈ F, p.1 < p.2) →
    Seeded F v K code G w → Caps F v K G w Q s P r T → (Fintype.card I : ℝ) * r ≤ 1 / 2 →
    (∀ U, 0 < edges F U → ∀ x, projection v (mix G w) U x * 2 ^ edges F U ≤ cap s P r T U.card) ∧
    (∑ U : Finset I, cap s P r T U.card) ≤ budget (Fintype.card I) P r T

/-- Coverage by a candidate family with (21) implies eligibility in the
weighted Janson theorem on the actual bits of that family. -/
def EligibleGoal : Prop :=
  ∀ (I X V J B : Type) [Fintype I] [LinearOrder I] [Fintype X] [Fintype J] [DecidableEq J]
    [DecidableEq B] (L : ℕ) (F : Finset (I × I)) (key : I × I → V → V → B)
    (v : X → I → V) (K : I → Finset J) (code : I → V → Seed J L)
    (G : Finset (Seed J L)) (w : Seed J L → X → ℝ) (Q : I → ℝ) (s : ℕ)
    (P r T : ℝ), (∀ p ∈ F, p.1 < p.2) → Distinct F key →
    Seeded F v K code G w → Caps F v K G w Q s P r T → (Fintype.card I : ℝ) * r ≤ 1 / 2 →
    Distribution (mix G w) ∧ energy (reserved F key v) (mix G w) ≤ budget (Fintype.card I) P r T

end Ramsey.ReserveJanson
