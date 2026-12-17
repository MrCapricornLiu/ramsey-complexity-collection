module
public import Ramsey.ReserveJanson.SpreadGoal

/-! # Recording only cells compatible with a common seed entry -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {H I V B X J : Type} {m k q L : ℕ}

abbrev Matrix (H I V : Type) := H → I × I → V → V → Prop

/-- The two maps record one shared seed entry for each pair of positions.
A missing entry is allowed, for instance on a discarded local label. -/
structure Compatible [Fintype V] (q L : ℕ) (D : Matrix H I V)
    (left right : H → I × I → V → Option (Fin L)) : Prop where
  positive : 0 < L
  size : Fintype.card V ≤ q
  balanced : ∀ h p c, L * (univ.filter fun a => left h p a = some c).card ≤ q
  common : ∀ h p a b, D h p a b → ∃ c, left h p a = some c ∧ right h p b = some c

def cells [Fintype I] [Fintype V] (D : Matrix H I V) (h : H) :
    Finset ((I × I) × V × V) :=
  univ.filter fun t => D h t.1 t.2.1 t.2.2

/-- The header determines the set of paid cells, so their bits can be written
in a fixed order depending on the header alone. -/
abbrev Book [Fintype I] [Fintype V] (D : Matrix H I V) :=
  Σ h : H, cells D h → Bool

def StorageGoal : Prop :=
  ∀ (H I V : Type) [Fintype H] [Fintype I] [Fintype V] (q L : ℕ)
    (D : Matrix H I V) (left right : H → I × I → V → Option (Fin L)),
    Compatible q L D left right →
    (∀ h p, (univ.filter fun t : V × V => D h p t.1 t.2).card ≤ q ^ 2 / L) ∧
    (∀ h, (cells D h).card ≤ Fintype.card I ^ 2 * (q ^ 2 / L)) ∧
    Fintype.card (Book D) ≤ Fintype.card H * 2 ^ (Fintype.card I ^ 2 * (q ^ 2 / L))

/-- A header allocates to each of 2^m names its bucket, local label and subdomain
number or marks it unused. Two bit matrices describe the groups and reserved
pairs, and a single bit specifies the colour. Invalid headers may be included. -/
abbrev Header (m k q : ℕ) :=
  (Fin (2 ^ m) → Option (Fin k × Fin q × Fin (2 ^ m))) ×
  ((Fin k × Fin k) → Bool) × ((Fin k × Fin k) → Bool) × Bool

abbrev Layout (m k q : ℕ) := Matrix (Header m k q) (Fin k) (Fin q)

def bitCount (m k q L : ℕ) : ℕ :=
  2 ^ m * (2 * m + 1) + 2 * k ^ 2 + 1 + k ^ 2 * (q ^ 2 / L)

def HeaderGoal : Prop :=
  ∀ (m k q L : ℕ) (D : Layout m k q)
    (left right : Header m k q → Fin k × Fin k → Fin q → Option (Fin L)),
    k * q ≤ 2 ^ m → Compatible q L D left right →
    Fintype.card (Book D) ≤ 2 ^ bitCount m k q L

/-- The witness here can depend on the fixed record. The candidate tuple map
and reserved bits themselves are determined by the record alone. -/
def Certified (J : Type) [Fintype J] [DecidableEq J] [Fintype X]
    (L : ℕ) (F : Finset (Fin k × Fin k)) (key : Fin k × Fin k → V → V → B)
    (v : X → Fin k → V) (s : ℕ) (P r T : ℝ) : Prop :=
  (∀ p ∈ F, p.1 < p.2) ∧ Distinct F key ∧
    ∃ (K : Fin k → Finset J) (code : Fin k → V → Seed J L)
      (G : Finset (Seed J L)) (w : Seed J L → X → ℝ) (Q : Fin k → ℝ),
      Seeded F v K code G w ∧ Caps F v K G w Q s P r T

/-- Finite bound after the seed, storage and Janson estimates. No independence
between records or conditioning on how a record was found is assumed. -/
def BookGoal : Prop :=
  ∀ (m k q L : ℕ) (D : Layout m k q)
    (left right : Header m k q → Fin k × Fin k → Fin q → Option (Fin L)),
    k * q ≤ 2 ^ m → Compatible q L D left right →
    ∀ (J Ω B : Type) [Fintype J] [DecidableEq J] [Fintype Ω] [Fintype B] [DecidableEq B]
      (X : Book D → Type) [∀ a, Fintype (X a)]
      (F : Book D → Finset (Fin k × Fin k))
      (key : Book D → Fin k × Fin k → Fin q → Fin q → B)
      (v : ∀ a, X a → Fin k → Fin q) (read : Book D → Ω ≃ (B → Bool))
      (s : ℕ) (P r T δ : ℝ), 0 < δ → (k : ℝ) * r ≤ 1 / 2 → budget k P r T ≤ δ →
      (𝔼 ω, flag (∃ a, Certified J L (F a) (key a) (v a) s P r T ∧
        Miss (reserved (F a) (key a) (v a)) (read a ω))) ≤
        (2 : ℝ) ^ bitCount m k q L * exp (-1 / (2 * δ))

end Ramsey.ReserveJanson
