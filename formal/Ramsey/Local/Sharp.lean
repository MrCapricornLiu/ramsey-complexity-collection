module
public import Ramsey.Local.Search
public import Ramsey.Local.Simulate
public import Ramsey.Core.Minimum

@[expose] public section

/-! # Short trees at half the input width

The polynomial query tree and both proof measures use the same budget:
at most one leaf per input. This conclusion concerns every labeling on
the same event as the two-sided local degree bounds.
-/

noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Module
namespace Ramsey.Local

variable {m d : ℕ} {g : RG m}

theorem Pieces.short_tree (h : Pieces g d) (hd : m ≤ d) (hd' : 1 ≤ d)
    (hu : Unsat (simple g)) :
    ∃ n, n+1 ≤ 2 * Fintype.card (ClauseIndex m) ∧
      ClauseTree (ramseyInputs (Positions m) (ZMod 2) g) d ∅ n ∧
      Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) d n) ∧
      ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) d n,
        π.used.card ≤ Fintype.card (ClauseIndex m) := by
  obtain ⟨n,hn,t⟩ := (h.tree hd hd' hu).clauseTree
  have hprod := t.products
  rw [supported_ramsey] at hprod
  obtain ⟨π,hπ⟩ := hprod
  refine ⟨n,hn,t,t.respc,π,?_⟩
  omega

def Sharp (m : ℕ) (G : SimpleGraph (Vert m)) : Prop :=
  let t := gap m
  Unsat G ∧ ∀ g : RG m, simple g = G →
    NoLocal g (m-t) ∧ Pieces g (m+t) ∧
    ∃ n, n+1 ≤ 2 * Fintype.card (ClauseIndex m) ∧
      ClauseTree (ramseyInputs (Positions m) (ZMod 2) g) (m+t) ∅ n ∧
      Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) (m+t) n) ∧
      ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) (m+t) n,
        π.used.card ≤ Fintype.card (ClauseIndex m)

theorem sharp_typical (hm : 64 ≤ m) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬∀ u : Equiv.Perm (Vert m), Sharp m (reindex u G))) ≤
      2 * (1/2:ℝ)^m := by
  refine le_trans ?_ (typical hm)
  apply Finset.expect_le_expect
  intro G _
  apply flag_mono
  intro hb h
  apply hb
  intro u
  obtain ⟨hu,hr⟩ := h u
  refine ⟨hu,fun g he => ?_⟩
  obtain ⟨hl,hp,_⟩ := hr g he
  exact ⟨hl,hp,hp.short_tree (by omega) (by omega) (he.symm ▸ hu)⟩

/-- At the width of a pair, handle the selector separately. -/
theorem short_at_pair_width (F : Type) [Field F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]
    (hu : Unsat (simple g)) (hd : 1 ≤ d)
    (hw : 2*m ≤ finrank (ZMod p) F * (p-1) * d) :
    ∃ n ≤ 6 * Fintype.card (ClauseIndex m) + 3,
      Nonempty (ResPC (ramseyInputs (Positions m) F g) d n) :=
  (representation_of_width F hw).short hd hu

end Ramsey.Local
