module
public import Ramsey.Detection
public import Ramsey.Embedding
public import Ramsey.Unary.Chance

/-! # Cross-row observations on a family of trials -/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {ι J V X T : Type}

/-- No repeated vertices within a trial. Across two different trials,
every shared vertex belongs to the same row in both, and at most one
row can be shared. -/
structure ChunkPacking (d : T → ι → J → V) : Prop where
  injective : ∀ t, Function.Injective (Function.uncurry (d t))
  sameRow : ∀ {t u i j x y}, d t i x = d u j y → i = j
  unique : ∀ {t u i j x y z w}, i ≠ j → d t i x = d u i y → d t j z = d u j w → t = u

abbrev ChunkRel (ι J : Type) := (ι × J) → (ι × J) → Prop

/-- Cross-row part of a graph seen through a trial's labels. -/
def cross (R : V → V → Prop) (d : ι → J → V) : ChunkRel ι J :=
  fun x y => x.1 ≠ y.1 ∧ R (d x.1 x.2) (d y.1 y.2)

/-- One trial uses an independent matrix of fair bits, combined by XOR. -/
def chunkEdges (ω : BitsGraph (ι × J)) : ChunkRel ι J :=
  fun x y => x.1 ≠ y.1 ∧ edge ω x y = true

/-- Restrict every row to the same relabeled subset of the trial. -/
def chunkFamily (R : ChunkRel ι J) (e : X ↪ J) : Family ι X where
  K S x := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R (i, e (x i)) (j, e (x j))
  empty _ := by simp
  shrink h hx := fun _ hi _ hj => hx _ (h hi) _ (h hj)
  locality h hx := by
    intro i hi j hj hij
    rw [← h i hi, ← h j hj]
    exact hx i hi j hj hij

variable {k B : ℕ}

/-- The integer value u + i v always lies below k B. -/
def affineIndex (r : Fin B × Fin B) (i : Fin k) : Fin (k*B) :=
  ⟨r.1.val + i.val * r.2.val, by
    calc
      _ < B + i.val * B := add_lt_add_of_lt_of_le r.1.isLt (Nat.mul_le_mul_left _ r.2.isLt.le)
      _ = (i.val + 1) * B := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ k * B := Nat.mul_le_mul_right _ i.isLt⟩

/-- Each row has k B disjoint chunks, each indexed by J. -/
def affineChunks (a : (Fin k × Fin (k*B) × J) ↪ V) (r : Fin B × Fin B)
    (i : Fin k) (x : J) : V := a (i, affineIndex r i, x)

end Ramsey.AdaptiveCode
