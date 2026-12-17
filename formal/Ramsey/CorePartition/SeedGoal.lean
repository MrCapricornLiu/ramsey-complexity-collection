module
public import Ramsey.CorePartition.GraphGoal
public import Ramsey.ReserveJanson.CoverGoal

/-! # Equal subdomains controlled by one shared seed -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

open ReserveJanson (Index Token Placement)

variable {k q L : ℕ} {G V : Type}

def retained (g : Fin k → G) (E : G → G → Prop) : Finset (Index k) :=
  univ.filter (fun p => p.1 < p.2 ∧ E (g p.1) (g p.2))

def width (T : Fin k → Finset (Fin q)) (K : Fin k → Finset (Index k))
    (L : ℕ) (i : Fin k) : ℕ := (T i).card / L ^ (K i).card

structure Slices (M : ℕ) (e : Fin k → Fin q → V) (F : Finset (Index k))
    (T : Fin k → Finset (Fin q)) (K : Fin k → Finset (Index k))
    (active : Fin k → Fin q → Prop) (code : Fin k → Fin q → Token k L)
    (Z : Finset (Token k L)) (U : Token k L → Fin k → Finset (Fin q)) : Prop where
  placement : Placement e F K active code
  alphabet : 0 < L
  many : Fintype.card (Token k L) ≤ 2 * Z.card
  disjoint : ∀ a ∈ F, Disjoint (K a.1) (K a.2)
  controls : ∀ i, (K i).card ≤ M^2
  positive : ∀ i, 0 < width T K L i
  size : ∀ z i, (U z i).card = width T K L i
  subset : ∀ z i, U z i ⊆ T i
  pins : ∀ z i, ∀ v ∈ U z i, active i v ∧ ∀ a ∈ K i, z a = code i v a
  paired : ∀ a ∈ F, ∀ u v,
    L ^ ((K a.1).card + (K a.2).card) *
      (univ.filter (fun z => u ∈ U z a.1 ∧ v ∈ U z a.2)).card ≤ Fintype.card (Token k L)
  atoms : ∀ z (S : Finset (Fin k)) (x : Fin k → Fin q),
    (∏ i ∈ S, flat (U z) i (x i)) ≤ ∏ i ∈ S, 1 / (width T K L i : ℝ)

def SeedGoal : Prop :=
  ∀ {k q L M : ℕ} {G V : Type} [Fintype G]
    {e : Fin k → Fin q → V} {g : Fin k → G} {E : G → G → Prop}
    {T : Fin k → Finset (Fin q)} {B : Table (Fin k) (Fin q)} {ν : ℝ},
    0 < k → 0 < L → Fintype.card G ≤ M → M ≤ k →
    Function.Injective (Function.uncurry e) →
    (∀ a, ¬ E a a) → (∀ a b, E a b ↔ E b a) →
    (∀ i, L ^ (M^2) ≤ (T i).card) →
    (∀ i j u v, B i j u v = B j i v u) →
    (∀ i j u v, |B i j u v| ≤ 1) →
    mixedC4 (flat T) B ≤ ν →
    ∃ (K : Fin k → Finset (Index k)) (active : Fin k → Fin q → Prop)
      (code : Fin k → Fin q → Token k L) (Z : Finset (Token k L))
      (U : Token k L → Fin k → Finset (Fin q)),
      Slices M e (retained g E) T K active code Z U ∧
      ∀ z ∈ Z, mixedC4 (flat (U z)) B ≤ 2 * (ν + 12/(k:ℝ))

end Ramsey.CorePartition
