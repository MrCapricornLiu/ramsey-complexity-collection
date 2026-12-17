module
public import Ramsey.TreeUpper.Scale

/-! # Ordinary regular resolution below the palette size -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.TreeUpper
open Palette Palette.Maximum TreeProfile BinaryRamsey.Branch
open BinaryRamsey (Vertex Position)

variable {m L : ℕ}

theorem part_fits (m : ℕ) : partBits m ≤ m :=
  (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)

/-- Names whose actual colour differs from their nominal colour. -/
def changed (p : Names m) : Finset (Vertex m) :=
  univ.filter fun x => ∃ u, p x (Fin.castLE (part_fits m) u) ≠ x (Fin.castLE (part_fits m) u)

theorem changed_le (p : Names m) : (changed p).card ≤ p.support.card := by
  apply card_le_card
  intro x hx
  obtain ⟨_,u,hu⟩ := mem_filter.mp hx
  exact Equiv.Perm.mem_support.mpr (fun h => hu (congrFun h _))

/-- The bound also holds when L counts only changes of colour. -/
theorem by_changes (hm : 8 ≤ m) (hl : L ≤ 2^partBits m) (p : Names m)
    (hp : (changed p).card ≤ L) :
    ∃ n ≤ 2^(4*(m+L*(partBits m+1))),
      ∃ height, LiteralTree (instanceGraph p) ∅ ∅ height n := by
  obtain ⟨hlo,hhi⟩ := palette_scale hm
  let idx := Fin.castLE (part_fits m)
  have fixed (x : Vertex m) (hx : x ∉ changed p) (u : Fin (partBits m)) :
      p x (idx u) = x (idx u) := by
    by_contra h
    exact hx (mem_filter.mpr ⟨mem_univ _,u,h⟩)
  have hG : ∀ x ∉ changed p, ∀ y ∉ changed p,
      (∀ u, x (idx u) = y (idx u)) → ¬(instanceGraph p).Adj x y := by
    intro x hx y hy he h
    apply h
    funext u
    exact (fixed x hx u).trans ((he u).trans (fixed y hy u).symm)
  obtain ⟨k,hk,ht⟩ := prefix_tree_count idx (Fin.castLE_injective _) (changed p) hp hG (by omega)
  exact ⟨k,(Nat.le_succ k).trans (hk.trans (node_scale hlo hhi hl)),ht⟩

theorem result : Ramsey.TreeProfile.UpperGoal := by
  intro m hm L hl p hp
  obtain ⟨k,hk,ht⟩ := by_changes hm hl.le p ((changed_le p).trans hp)
  exact ⟨k,hk.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))),ht⟩

end Ramsey.TreeUpper
