module
public import Ramsey.Sampling

/-! # Weighted hits of prescribed sets of fair bits

Each record chooses the candidate set, required bit sets and the way of reading
the random input. Admissibility depends only on that record. The union is taken
on the original uniform space, so the record may be chosen after the input.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {X B I V : Type}

/-- A candidate succeeds when all the bits in its set are true. -/
def Hit (S : Finset B) (g : B → Bool) : Prop :=
  ∀ b ∈ S, g b = true

def Miss (A : X → Finset B) (g : B → Bool) : Prop :=
  ¬ ∃ x, Hit (A x) g

/-- Disjoint pairs make zero contribution. -/
def cost (j : ℕ) : ℝ :=
  if j = 0 then 0 else 2 ^ j

def Distribution [Fintype X] (w : X → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1

/-- Ordered pairs with replacement, including the diagonal. -/
def energy [Fintype X] [DecidableEq B] (A : X → Finset B) (w : X → ℝ) : ℝ :=
  ∑ x, w x * ∑ y, w y * cost (A x ∩ A y).card

/-- No common size or distinctness assumption on the sets of required bits. -/
def JansonGoal : Prop :=
  ∀ (X B : Type) [Fintype X] [Fintype B] [DecidableEq B]
    (A : X → Finset B) (w : X → ℝ) (D : ℝ), Distribution w → 0 < D →
    energy A w ≤ D → (𝔼 g, flag (Miss A g)) ≤ exp (-1 / (2 * D))

def agree [Fintype I] (v : X → I → V) (x y : X) : Finset I :=
  univ.filter fun i => v x i = v y i

/-- Mass at the restriction of the tuple of x to the positions in U. -/
def projection [Fintype X] (v : X → I → V) (w : X → ℝ) (U : Finset I) (x : X) : ℝ :=
  ∑ y, w y * flag (∀ i ∈ U, v x i = v y i)

/-- In the application e counts reserved position pairs and M bounds the
largest atom in each projection. It suffices to upper bound the shared bits. -/
def ProjectionGoal : Prop :=
  ∀ (X B I V : Type) [Fintype X] [DecidableEq B] [Fintype I] [DecidableEq I]
    (A : X → Finset B) (v : X → I → V) (w : X → ℝ)
    (e : Finset I → ℕ) (M : Finset I → ℝ), Distribution w →
    (∀ x y, (A x ∩ A y).card ≤ e (agree v x y)) →
    (∀ U, 0 < e U → ∀ x, projection v w U x ≤ M U) →
    energy A w ≤ ∑ U : Finset I, M U * cost (e U)

/-- An admissible distribution exists before the random bits are read. -/
def Eligible [Fintype X] [DecidableEq B] (A : X → Finset B) (D : ℝ) : Prop :=
  ∃ w, Distribution w ∧ energy A w ≤ D

/-- Different records may use different candidates, labels and polarities.
The readout for each fixed record identifies the uniform input with fair bits. -/
def RecordsGoal : Prop :=
  ∀ (R Ω B : Type) [Fintype R] [Fintype Ω] [Fintype B] [DecidableEq B]
    (X : R → Type) [∀ r, Fintype (X r)] (A : ∀ r, X r → Finset B)
    (read : R → Ω ≃ (B → Bool)) (D : ℝ), 0 < D →
    (𝔼 ω, flag (∃ r, Eligible (A r) D ∧ Miss (A r) (read r ω))) ≤
      Fintype.card R * exp (-1 / (2 * D))

/-- The union bound vanishes when the number of bits per record is o(1/D). -/
def DecayGoal : Prop :=
  ∀ (b : ℕ → ℕ) (D : ℕ → ℝ), (∀ᶠ m in Filter.atTop, 0 < D m) →
    Filter.Tendsto D Filter.atTop (nhds 0) →
    Filter.Tendsto (fun m => (b m : ℝ) * D m) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun m => (2 : ℝ) ^ b m * exp (-1 / (2 * D m)))
      Filter.atTop (nhds 0)

end Ramsey.ReserveJanson
