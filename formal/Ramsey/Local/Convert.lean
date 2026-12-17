module
public import Ramsey.Local.Model

@[expose] public section

/-! # One Boolean product per equation clause

Multiplying the values of every polynomial in a clause gives the indicator
of its falsifying assignments over the two-element field. This leaves the
node indexing, initial lines and premise relation intact.
-/

noncomputable section
open scoped Classical BigOperators
open MvPolynomial Ramsey.Parity
namespace Ramsey.Local

/-- A line-by-line simulation, including empty clauses and zero products. -/
theorem single_products_exact {ι α : Type} [Fintype α] {a n : ℕ}
    {g : BitsGraph (α → Bool)} (h : ResPC (ramseyInputs ι (ZMod 2) g) a n) :
    ∃ π : ProductProof (leaf ι g) a n,
      (∀ i, π.count i = 1) ∧
      (∀ i x, π.line i x ≠ 0 ↔ falsifies (h.line i) x) ∧
      π.used.card ≤ n := by
  let line (i : Fin n) : Func (Var ι α) := ∏ p ∈ h.line i, booleanEval p
  have he (i : Fin n) (x : Var ι α → Bool) : line i x ≠ 0 ↔ falsifies (h.line i) x := by
    unfold line falsifies
    rw [Finset.prod_apply,Finset.prod_ne_zero_iff]
  have hp (i : Fin n) : IsProduct a (line i) :=
    ⟨MvPolynomial (Var ι α) (ZMod 2),h.line i,booleanEval,
      fun p h' => booleanEval_mem_rm p (h.bound i p h'),rfl⟩
  have hr (i : Fin n) : leaf ι g {x | line i x ≠ 0} ∨
      ∃ j k, j < i ∧ k < i ∧ ∀ x, line i x ≠ 0 → line j x ≠ 0 ∨ line k x ≠ 0 := by
    rcases h.rule i with ⟨_,⟨j,k,hjk,u,v,rfl⟩,hi⟩ | ⟨j,k,hj,hk,hi⟩
    · exact .inl ⟨j,k,hjk,u,v,fun x hx => hi x ((he i x).mp hx)⟩
    · exact .inr ⟨j,k,hj,hk,fun x hx =>
        (hi x ((he i x).mp hx)).imp (he j x).mpr (he k x).mpr⟩
  have hroot : ∃ i, line i = 1 := by
    obtain ⟨i,hi⟩ := h.root
    refine ⟨i,?_⟩
    funext x
    exact (show ∀ y : ZMod 2, y ≠ 0 → y = 1 by decide) _ ((he i x).mpr (hi x))
  let π : ProductProof (leaf ι g) a n :=
    ⟨fun _ => 1,fun i _ => line i,fun i _ => hp i,line,fun _ => by simp,hr,hroot⟩
  refine ⟨π,fun _ => rfl,he,le_trans (Finset.card_le_card (t:=Finset.univ.image line) ?_) ?_⟩
  · intro f hf
    obtain ⟨_,i,_,rfl⟩ := (π.mem_used f).mp hf
    exact Finset.mem_image_of_mem line (Finset.mem_univ i)
  · exact Finset.card_image_le.trans (by simp)

/-- A binary Ramsey refutation of length n uses at most n distinct
nonzero products, with the same bound on the degree of each factor. -/
theorem single_products {m a n : ℕ} {g : RG m}
    (h : ResPC (ramseyInputs (Positions m) (ZMod 2) g) a n) :
    ∃ π : ProductProof (leaf (Positions m) g) a n, π.used.card ≤ n := by
  obtain ⟨π,_,_,hπ⟩ := single_products_exact h
  exact ⟨π,hπ⟩

end Ramsey.Local
