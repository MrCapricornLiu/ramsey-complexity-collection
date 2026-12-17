module
public import Mathlib

/-! # A finite lift of a monochromatic clique cap -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CliqueLift

variable {k q p B N : ℕ} {V Z : Type}

/-- The diagonal of the edge-colouring function is irrelevant. -/
def Mono (e : V → V → Fin k) (c : Fin k) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → e x y = c

def Capped (e : V → V → Fin k) (q : ℕ) : Prop :=
  ∀ c S, Mono e c S → S.card ≤ q

/-- Labels may depend on the colour. Every single-label clique has cap p. -/
def Partition (e : V → V → Fin k) (p : ℕ) (L : Fin k → V → Z) : Prop :=
  ∀ c S, Mono e c S → ∀ z, (∀ x ∈ S, L c x = z) → S.card ≤ p

def Unlabelled (k q N : ℕ) : Prop :=
  ∃ e : Fin N → Fin N → Fin k, (∀ x y, e x y = e y x) ∧ Capped e q

def Built (k q p B N : ℕ) : Prop :=
  ∃ e : Fin N → Fin N → Fin k, (∀ x y, e x y = e y x) ∧ Capped e q ∧
    ∃ L : Fin k → Fin N → Fin B, Partition e p L

theorem Built.unlabelled (h : Built k q p B N) : Unlabelled k q N := by
  obtain ⟨e,hs,hq,_⟩ := h
  exact ⟨e,hs,hq⟩

theorem initial (k : ℕ) (hk : 0 < k) : Built k 1 1 1 1 := by
  have h (S : Finset (Fin 1)) : S.card ≤ 1 := by simpa using card_le_univ S
  exact ⟨fun _ _ => ⟨0,hk⟩,fun _ _ => rfl,fun _ S _ => h S,
    fun _ _ => 0,fun _ S _ _ _ => h S⟩

/-- At least one side of each pair predicts a coordinate correctly. -/
def Cover (M s : ℕ) : Prop :=
  ∃ f g : (Fin s → Fin M) → (Fin s → Fin M),
    ∀ x y, ∃ i, x i = f y i ∨ y i = g x i

/-- The indices distinguish the packed sets. Swapping i and l in
the last condition bounds the other directed difference. -/
def Pack (k b s j D : ℕ) : Prop :=
  ∀ U : Finset (Fin k), U.card = j*b →
    ∃ P : Fin D → Finset (Fin k), (∀ i, P i ⊆ U ∧ (P i).card = b) ∧
      ∀ i l, i ≠ l → s ≤ (P i \ P l).card

def LiftGoal : Prop :=
  ∀ (k q p B N b H s : ℕ) (D : ℕ → ℕ),
    0 < k → 0 < p → 0 < B → 0 < b → 0 < H → 0 < s → H*b ≤ k →
    Built k q p B N → Cover (H*B) s → (∀ j ∈ Icc 1 H, Pack k b s j (D j)) →
    Built k (q+p) q (H+1) (N * ∏ j ∈ Icc 1 H, D j)

end Ramsey.CliqueLift
