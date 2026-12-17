module
public import Ramsey.Guards.Average

/-! # Random multipartite graphs and the dimension of vector tests -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

abbrev Vertex (r n : ℕ) := Fin (r+r) ×ₗ Fin n
abbrev Bits (r n : ℕ) := Vertex r n × Vertex r n → Bool
abbrev Side (r n : ℕ) := Fin r → Fin n
abbrev Tables (r n d : ℕ) :=
  Fin r → Fin r → Fin n → Fin n → Fin d → ZMod 2

variable {r n : ℕ}

def left (i : Fin r) (x : Fin n) : Vertex r n := toLex (Fin.castAdd r i, x)
def right (j : Fin r) (y : Fin n) : Vertex r n := toLex (Fin.natAdd r j, y)

/-- One fair bit for each ordered pair. Only the strictly increasing
coordinates are inspected, with the same bit used in both directions. -/
def graph (ω : Bits r n) : SimpleGraph (Vertex r n) where
  Adj u v := u ≠ v ∧ ω (min u v, max u v) = true
  symm := ⟨fun u v h => ⟨Ne.symm h.1, by rw [min_comm,max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Vector tests supported on missing cross edges. The premise about
missing edges applies only after each of the two internal clique checks. -/
def Tests (G : SimpleGraph (Vertex r n)) (d : ℕ) (T : Tables r n d) : Prop :=
  (∀ i j x y, G.Adj (left i x) (right j y) → T i j x y = 0) ∧
  ∀ X Y : Side r n,
    (∀ i i', i ≠ i' → G.Adj (left i (X i)) (left i' (X i'))) →
    (∀ j j', j ≠ j' → G.Adj (right j (Y j)) (right j' (Y j'))) →
    (∃ i j, ¬G.Adj (left i (X i)) (right j (Y j))) →
    (∑ i, ∑ j, T i j (X i) (Y j)) ≠ 0

def Hard (G : SimpleGraph (Vertex r n)) : Prop :=
  ∀ d T, Tests G d T → r*r ≤ 4*d

def Sharp (G : SimpleGraph (Vertex r n)) (ε : ℝ) : Prop :=
  ∀ d T, Tests G d T →
    (r : ℝ)^2 * (Real.log (4/3) / Real.log 2) ≤ d + ε

def TestsGoal : Prop :=
  ∀ᶠ a : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ a/4096 →
    (𝔼 ω : Bits r (2^a), mark (¬ Hard (graph ω))) < 1/4

/-- Uniformity includes every admissible number of parts, with no
restriction to powers of two for the part size. -/
def SharpGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → 2^(4096*r) ≤ n →
    (𝔼 ω : Bits r n, mark (¬ Sharp (graph ω) ε)) < ε


end Ramsey.Signed
