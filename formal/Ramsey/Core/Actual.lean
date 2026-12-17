module
public import Ramsey.Core.Exact
public import Ramsey.LargeWidth

@[expose] public section

/-! # Original (unweakened) inputs and the exact number of clause indices -/

noncomputable section
open scoped Classical
namespace BinaryRamsey

theorem clause_index_card (m : ℕ) :
    Fintype.card (ClauseIndex m) = (3*m).choose 2 * (2^m)^2 := by
  unfold ClauseIndex
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_subtype,Fintype.card_product_filter_lt]
  simp [Position,Vertex,sq]

end BinaryRamsey

namespace Ramsey.Core
open StrictResPC (indicator literal_degree indicator_one)
open Parity (Func K V ProductProof Point)
open MvPolynomial (totalDegree_finsetProd)

variable {σ I : Type} {B : I → Finset (σ × Bool)} {w u : ℕ}

/-- On the binary field, equality of supports means equality of the
functions. This requires the input itself as the initial line. -/
def Actual (B : I → Finset (σ × Bool)) (U : Set (Point σ)) : Prop :=
  ∃ i, U = {x | booleanEval (indicator K (B i)) x ≠ 0}

theorem actual_upper [Fintype σ] (hB : ∀ i, (B i).card ≤ w)
    (hm : u ∈ coreSizes B) :
    ∃ π : ProductProof (Actual B) w (u+u), π.used.card ≤ u+u+1 := by
  obtain ⟨U,hu,hx⟩ := hm
  push Not at hx
  let e : Fin u ≃ U := (Fintype.equivFinOfCardEq (by simpa using hu)).symm
  let P := fun i : Fin u => booleanEval (indicator K (B (e i).val))
  have hd (i : Fin u) : P i ∈ V σ w := by
    apply booleanEval_mem_rm
    unfold indicator
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _l ∈ B (e i).val, 1 := Finset.sum_le_sum fun l _ => literal_degree K l
      _ ≤ w := by simpa using hB (e i).val
  have hl (i : Fin u) : Actual B {x | P i x ≠ 0} := ⟨_,rfl⟩
  have hc (x : Point σ) : ∃ i, P i x ≠ 0 := by
    obtain ⟨j,hj,h⟩ := hx x
    refine ⟨e.symm ⟨j,hj⟩,?_⟩
    unfold P
    rw [e.apply_symm_apply]
    exact ((indicator_one K (B j) x).mpr h).trans_ne one_ne_zero
  obtain ⟨π⟩ := Parity.prefix_proof P hd hl hc
  obtain ⟨D,_,h⟩ := π.products
  exact ⟨D,h⟩

end Ramsey.Core
