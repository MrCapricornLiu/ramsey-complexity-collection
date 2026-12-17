module
public import Ramsey.ReserveJanson.LocalGoal
public import Ramsey.ReserveJanson.MinimumGoal

/-! # Stability in the original vertex set

Each selector may use a different set of positions. The symmetric difference
counts actual indexed clauses. The two-colour conclusion includes collisions,
and applies in particular to every near-minimum indexed subformula.
-/

@[expose] public section
noncomputable section
open Finset Function Filter BinaryRamsey
open scoped Classical BigOperators Topology symmDiff
namespace Ramsey.ReserveJanson

variable {V : Type} {k m : ℕ}

abbrev Column (k : ℕ) (V : Type) := PricePair k × V × V

def columns [Fintype V] (R : Forbidden k V) : Finset (Column k V) :=
  univ.filter fun t => t.2.1 ≠ t.2.2 ∧ R t.1.1.1 t.1.1.2 t.2.1 t.2.2

def complete [Fintype V] (E : V → V → Bool) (c : Bool) (U : Finset (Fin k)) :
    Finset (Column k V) :=
  univ.filter fun t => t.1.1.1 ∈ U ∧ t.1.1.2 ∈ U ∧ t.2.1 ≠ t.2.2 ∧ E t.2.1 t.2.2 ≠ c

def Balanced [Fintype V] (ε : ℝ) (E : V → V → Bool) : Prop :=
  ∀ c : Bool, (∑ x : V × V, flag (x.1 ≠ x.2 ∧ E x.1 x.2 ≠ c)) ≤
    (1/2 + ε) * (Fintype.card V : ℝ)^2

def BalanceGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
    (𝔼 g : RG m, flag (¬ Balanced ε (edge g))) ≤ η

def NearSize (m : ℕ) (ε : ℝ) (U : Finset (Position m)) : Prop :=
  |(U.card : ℝ) - 2*m| ≤ ε*m

def StableSelector (m : ℕ) (ε δ : ℝ) (g : RG m) : Prop :=
  ∀ (c : Bool) (R : Forbidden (3*m) (Vertex m)),
    Opposite (edge g) c R → Covers R →
    volume R ≤ (1+δ) * (m : ℝ)^2 * ((2 : ℝ)^m)^2 →
    ∃ U : Finset (Position m), NearSize m ε U ∧
      ((columns R ∆ complete (edge g) c U).card : ℝ) ≤ ε * (m : ℝ)^2 * ((2 : ℝ)^m)^2

def StableCore (m : ℕ) (ε δ : ℝ) (g : RG m) : Prop :=
  ∀ T : Finset (ClauseIndex m),
    (¬ ∃ x : Assignment m, ∀ t ∈ T, ∃ l ∈ Core.signed g t, x l.1 = l.2) →
    ((T.card : ℝ) ≤ 2*(1+δ) * (m : ℝ)^2 * ((2 : ℝ)^m)^2 ∨
      ∃ u, IsLeast (Core.coreSizes (Core.signed g)) u ∧ (T.card : ℝ) ≤ (1+δ)*u) →
    ∃ U : Bool → Finset (Position m), (∀ c, NearSize m ε (U c)) ∧
      ((T ∆ (complete (edge g) false (U false) ∪ complete (edge g) true (U true))).card : ℝ)
        ≤ ε * (m : ℝ)^2 * ((2 : ℝ)^m)^2

def Stable (m : ℕ) (ε δ : ℝ) (G : SimpleGraph (Vertex m)) : Prop :=
  ∀ σ : Equiv.Perm (Vertex m), ∀ g : RG m, simple g = reindex σ G →
    StableSelector m ε δ g ∧ StableCore m ε δ g

def StabilityGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ Tendsto
    (fun m => 𝔼 G : SimpleGraph (Vertex m), flag (Stable m ε δ G)) atTop (𝓝 1)

end Ramsey.ReserveJanson
