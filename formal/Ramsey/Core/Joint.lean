module
public import Ramsey.Core.Branch
public import Ramsey.Core.ReduceLines
public import Ramsey.Core.Values

@[expose] public section

/-! # Exact costs for the Ramsey clauses, with no charge for the selector

All the optima refer to the same minimum subformula size in the original
model. The two product bounds use the convention allowing weakened inputs.
-/

noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Module
namespace Ramsey.Core

open StrictResPC (indicator)
open Parity (ProductProof leaf)

variable {m p a w u : ℕ} {g : RG m}

theorem ramsey_equations (F : Type) [Field F] [Fact p.Prime]
    [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]
    (ha : 1 ≤ a) (hw : 2*m ≤ finrank (ZMod p) F * (p-1) * a)
    (hu : IsLeast (coreSizes (signed g)) u) :
    IsLeast {s | Nonempty (StrictResPC (StrictResPC.clause F ∘ signed g) a s)} (2*u-1) ∧
      IsLeast {s | Nonempty (ResPC (ramseyInputs (Positions m) F g) a s)} (2*u-1) := by
  rw [← range_eq]
  exact branch_optimum F none ha hw (signed_width g) hu

theorem ramsey_products (hw : 1 ≤ w) (hm : 2*m ≤ w)
    (hu : IsLeast (coreSizes (signed g)) u) :
    (∃ π : ProductProof (leaf (Positions m) g) w (2*u-1), π.used.card = u) ∧
      (∀ d n, ∀ π : ProductProof (leaf (Positions m) g) d n, 2*u-1 ≤ n ∧ u ≤ π.used.card) := by
  rw [← inputs_eq]
  obtain ⟨π,hπ⟩ := selector_upper none hw (fun t => (signed_width g t).trans hm) hu.1
  exact ⟨⟨π,le_antisymm hπ (products_lower hu π)⟩,fun _ _ p =>
    ⟨products_lines_lower hu p,products_lower hu p⟩⟩

theorem ramsey_joint (h : Unsat (simple g)) :
    ∃ u, IsLeast (subformulaSizes (simple g)) u ∧ u ≤ (3*m).choose 2 * (2^m)^2 ∧
    (∀ (p a : ℕ) (F : Type) [Field F] [Fact p.Prime] [Algebra (ZMod p) F]
       [FiniteDimensional (ZMod p) F], 1 ≤ a → 2*m ≤ finrank (ZMod p) F * (p-1) * a →
       IsLeast {s | Nonempty (StrictResPC (StrictResPC.clause F ∘ signed g) a s)} (2*u-1) ∧
       IsLeast {s | Nonempty (ResPC (ramseyInputs (Positions m) F g) a s)} (2*u-1)) ∧
    (∀ w, 1 ≤ w → 2*m ≤ w →
      ∃ π : ProductProof (leaf (Positions m) g) w (2*u-1), π.used.card = u) ∧
    (∀ d n, ∀ π : ProductProof (leaf (Positions m) g) d n, 2*u-1 ≤ n ∧ u ≤ π.used.card) := by
  obtain ⟨v,hv,hv',hc⟩ := least_exists g h
  exact ⟨v,hv',hc,fun _ _ F _ _ _ _ ha hw => ramsey_equations F ha hw hv,
    fun _ hw hm => (ramsey_products hw hm hv).1,
    (ramsey_products (w:=2*m+1) (by omega) (by omega) hv).2⟩

end Ramsey.Core
