module
public import Ramsey.ReserveJanson.ScaleGoal
public import Ramsey.GraphModel

/-! # The information supplied by the preceding construction

There are k places and q local labels per place. The unused label fields can
have arbitrary codes. A seed has one L-ary entry for each ordered pair of
places, enough to name all group-pair coordinates. Unused entries are free.
All choices in Prepared, including all the distributions, may depend on the
input graph and on the proposed cover.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

abbrev Index (k : ℕ) := Fin k × Fin k
abbrev Tuple (k q : ℕ) := Fin k → Fin q
abbrev Token (k L : ℕ) := Seed (Index k) L
abbrev Forbidden (k : ℕ) (V : Type) := Fin k → Fin k → V → V → Prop

variable {k q L : ℕ} {V : Type}

/-- Only entries at increasing positions with distinct names are tested. -/
def Opposite (E : V → V → Bool) (c : Bool) (R : Forbidden k V) : Prop :=
  ∀ i j, i < j → ∀ u v, u ≠ v → R i j u v → E u v ≠ c

def Covers (R : Forbidden k V) : Prop :=
  ∀ a : Fin k → V, Injective a → ∃ i j, i < j ∧ R i j (a i) (a j)

/-- Coordinates in a mask determine the subdomain. The fibre bound is only
needed for active labels. For a nonreserved pair one common entry suffices.
Disjointness on reserved pairs occurs in Seeded.disjoint. -/
structure Placement (e : Fin k → Fin q → V) (F : Finset (Index k))
    (K : Fin k → Finset (Index k)) (active : Fin k → Fin q → Prop)
    (code : Fin k → Fin q → Token k L) : Prop where
  buckets : Injective (uncurry e)
  ordered : ∀ p ∈ F, p.1 < p.2
  fits : ∀ i, L ^ (K i).card ≤ q
  balanced : ∀ i, ∀ j ∈ K i, ∀ c : Fin L,
    L * (univ.filter fun a => active i a ∧ code i a j = c).card ≤ q
  common : ∀ i j, i < j → (i,j) ∉ F → ∃ t ∈ K i, t ∈ K j

/-- Positive probability uses only active labels, and avoids all forbidden
cells on nonreserved pairs. The seed entries are enforced by Seeded.pins. -/
def Avoids (R : Forbidden k V) (e : Fin k → Fin q → V) (F : Finset (Index k))
    (active : Fin k → Fin q → Prop) (G : Finset (Token k L))
    (w : Token k L → Tuple k q → ℝ) : Prop :=
  ∀ z ∈ G, ∀ x, 0 < w z x → (∀ i, active i (x i)) ∧
    ∀ i j, i < j → (i,j) ∉ F → ¬ R i j (e i (x i)) (e j (x j))

/-- A lower bound Q on the retained sizes, and the two bounds in (21).
Only these estimates are used from the forward and reverse calculations. -/
structure PerSeed (F : Finset (Index k)) (K : Fin k → Finset (Index k))
    (G : Finset (Token k L)) (w : Token k L → Tuple k q → ℝ) (Q : Fin k → ℝ)
    (s : ℕ) (P A T : ℝ) : Prop where
  localSize : ∀ i, A ≤ Q i
  combined : ∀ i, P ≤ (L : ℝ) ^ (K i).card * Q i
  small : ∀ z ∈ G, ∀ U : Finset (Fin k), U.card ≤ s → ∀ x,
    projection id (w z) U x * (∏ i ∈ U, Q i) ≤ 3 * 2 ^ (U.card.choose 2)
  large : ∀ z ∈ G, ∀ U : Finset (Fin k), s < U.card → ∀ x,
    projection id (w z) U x * 2 ^ edges F U ≤ T

def Prepared (q L s : ℕ) (P A T : ℝ) (R : Forbidden k V) : Prop :=
  ∃ (e : Fin k → Fin q → V) (F : Finset (Index k)) (K : Fin k → Finset (Index k))
    (active : Fin k → Fin q → Prop) (code : Fin k → Fin q → Token k L)
    (G : Finset (Token k L)) (w : Token k L → Tuple k q → ℝ) (Q : Fin k → ℝ),
    Placement e F K active code ∧ Seeded F id K code G w ∧
    Avoids R e F active G w ∧ PerSeed F K G w Q s P A T

def Obstruction (k q L s : ℕ) (P A T : ℝ) (E : V → V → Bool) : Prop :=
  ∃ (c : Bool) (R : Forbidden k V),
    Opposite E c R ∧ Covers R ∧ Prepared q L s P A T R

def localFloor (m : ℕ) (lam : ℝ) : ℝ := (2 : ℝ) ^ ((1 - 2 * lam) * (m : ℝ))

def Exceptional (m q L : ℕ) (C : ℝ) (d : ℕ) (lam τ γ : ℝ) (E : V → V → Bool) : Prop :=
  Obstruction (3 * m) q L (cutoff m τ) (fullSize m C d) (localFloor m lam) (largeError m γ) E

/-- A permutation of the XOR input makes the desired colour read true
at the ordered bit of each pair, while keeping the full cube uniform. -/
def ReadGoal : Prop :=
  ∀ (V : Type) (k q : ℕ) (e : Fin k → Fin q → V) (F : Finset (Index k)) (c : Bool),
    Injective (uncurry e) → (∀ p ∈ F, p.1 < p.2) →
    Distinct F (fun p a b => (e p.1 a, e p.2 b)) ∧
    ∃ read : BitsGraph V ≃ (V × V → Bool), ∀ g, ∀ p ∈ F, ∀ a b,
      read g (e p.1 a, e p.2 b) = true ↔ edge g (e p.1 a) (e p.2 b) = c

/-- The certificate family is chosen before the graph. It stores no table
of distribution weights. Existence of a witness in the finite energy test
is sufficient and the witness itself can depend on the graph. -/
def ReverseGoal : Prop :=
  ∀ (m k q L s : ℕ) (P A r T δ : ℝ), k * q ≤ 2 ^ m → q + 1 ≤ 2 ^ m → k ^ 3 ≤ 2 ^ m →
    0 < L → 2 ≤ s → 0 < P → 0 ≤ r → 0 ≤ T → 2 ^ s ≤ r * A →
    (k : ℝ) * r ≤ 1 / 2 → budget k P r T ≤ δ →
    ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 2 ^ m →
    ∃ (R : Type) (_ : Fintype R) (X : R → Type) (_ : ∀ a, Fintype (X a))
      (bits : ∀ a, X a → Finset (V × V)) (read : R → BitsGraph V ≃ (V × V → Bool)),
      Fintype.card R ≤ 2 ^ bitCount m k q L ∧
      ∀ g, Obstruction k q L s P A T (edge g) →
        ∃ a, Eligible (bits a) δ ∧ Miss (bits a) (read a g)

def GraphFiniteGoal : Prop :=
  ∀ (m k q L s : ℕ) (P A r T δ : ℝ), k * q ≤ 2 ^ m → q + 1 ≤ 2 ^ m → k ^ 3 ≤ 2 ^ m →
    0 < L → 2 ≤ s → 0 < P → 0 ≤ r → 0 ≤ T → 2 ^ s ≤ r * A →
    (k : ℝ) * r ≤ 1 / 2 → budget k P r T ≤ δ → 0 < δ →
    ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 2 ^ m →
    (𝔼 g : BitsGraph V, flag (Obstruction k q L s P A T (edge g))) ≤
      (2 : ℝ) ^ bitCount m k q L * Real.exp (-1 / (2 * δ))

def GraphGoal : Prop :=
  ∀ (C : ℝ) (d : ℕ) (lam τ γ ζ : ℝ) (q L : ℕ → ℕ),
    0 < C → 0 < τ → 2 * lam + τ < 1 / 3 → 0 < γ → 0 < ζ → ζ < 1 →
    (∀ᶠ m : ℕ in Filter.atTop, 3 * m * q m ≤ 2 ^ m ∧ (2 : ℝ) ^ (ζ * (m : ℝ)) ≤ L m) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in Filter.atTop,
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 2 ^ m →
      (𝔼 g : BitsGraph V, flag (Exceptional m (q m) (L m) C d lam τ γ (edge g))) ≤ ε

def SimpleGoal : Prop :=
  ∀ (C : ℝ) (d : ℕ) (lam τ γ ζ : ℝ) (q L : ℕ → ℕ),
    0 < C → 0 < τ → 2 * lam + τ < 1 / 3 → 0 < γ → 0 < ζ → ζ < 1 →
    (∀ᶠ m : ℕ in Filter.atTop, 3 * m * q m ≤ 2 ^ m ∧ (2 : ℝ) ^ (ζ * (m : ℝ)) ≤ L m) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in Filter.atTop,
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 2 ^ m →
      (𝔼 G : SimpleGraph V, flag (Exceptional m (q m) (L m) C d lam τ γ
        (fun u v => decide (G.Adj u v)))) ≤ ε

end Ramsey.ReserveJanson
