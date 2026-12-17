module
public import Ramsey.CorePartition.GraphGoal
public import Ramsey.ReserveJanson.CoverGoal

/-! # Disjoint position buckets for a possibly adaptive family of columns -/

@[expose] public section
noncomputable section
open Finset Function Filter
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

abbrev PricePair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

variable {k q : ℕ} {V : Type}

def volume [Fintype V] (R : Forbidden k V) : ℝ :=
  ∑ p : PricePair k, ∑ x : V × V, flag (x.1 ≠ x.2 ∧ R p.1.1 p.1.2 x.1 x.2)

/-- A clause with its positions reversed is read with its names reversed. -/
def blocked (R : Forbidden k V) (e : Fin k → Fin q → V) (i j : Fin k) (u v : Fin q) : Prop :=
  (i < j ∧ R i j (e i u) (e j v)) ∨ (j < i ∧ R j i (e j v) (e i u))

def bucketCost (R : Forbidden k V) (e : Fin k → Fin q → V) : ℝ :=
  CorePartition.inputCost (fun _ _ => 1 / (q : ℝ)) (fun i j u v => flag (blocked R e i j u v))

def bucketSize (m : ℕ) : ℕ := 2 ^ m / (3 * m)

def BucketGoal : Prop :=
  ∀ {k q n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (R : Forbidden k V),
    Fintype.card V = n → 0 < q → 2 ≤ n → k * q ≤ n →
    ∃ e : Fin k → Fin q → V, Injective (uncurry e) ∧
      bucketCost R e ≤ volume R / ((n : ℝ) * (n - 1))

def BucketSizeGoal : Prop :=
  ∀ᶠ m : ℕ in atTop, 0 < bucketSize m ∧ 3 * m * bucketSize m ≤ 2 ^ m ∧
    2 ^ m ≤ 6 * m * bucketSize m ∧ 2 ^ m ≤ m * 6 * bucketSize m

def SparseGoal : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} {R : Forbidden (3*m) V},
      Fintype.card V = 2 ^ m → 0 < q → 3 * m * q ≤ 2 ^ m →
      volume R ≤ (1 - ε) * (m : ℝ)^2 * ((2 : ℝ)^m)^2 →
      ∃ e : Fin (3*m) → Fin q → V, Injective (uncurry e) ∧
        bucketCost R e ≤ (1 - 3*ε/4) * (m : ℝ)^2

end Ramsey.ReserveJanson
