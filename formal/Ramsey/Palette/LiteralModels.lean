module
public import Ramsey.Palette.Compile
public import Ramsey.Strict
public import Ramsey.SingleZero

@[expose] public section

/-! # Semantic proofs from ordinary resolution on the clique formula

Replace each literal by a linear equation with exactly the same truth set.
Over the binary field the product of the equation polynomials indicates
falsity of the whole clause. Both translations keep every line on the
original label bits and use the original input pairs.
-/

noncomputable section
open scoped Classical
open Finset MvPolynomial Ramsey
namespace BinaryRamsey.Branch

variable {m n k : ℕ} {g : RG m}

/-- Only singleton equations can reach a line of an ordinary derivation. -/
private theorem singleton_lines {G : SimpleGraph (Vertex m)} {line : Fin k → Clause m}
    (hl : ∀ i, LiteralLine G line i) (i : Fin k) :
    ∀ e ∈ line i, ∃ (z : Variable m) (b : Bool), e = ({z},b) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro e he
    rcases hl i with ⟨u,v,_,x,y,_,hi⟩ | ⟨j,l,hj,hl,A,B,z,_,h₁,h₂,h₃⟩
    · rw [hi, clause] at he
      rcases mem_union.mp he with h | h
      · obtain ⟨r,_,rfl⟩ := mem_image.mp h
        exact ⟨_,_,rfl⟩
      · obtain ⟨r,_,rfl⟩ := mem_image.mp h
        exact ⟨_,_,rfl⟩
    · rw [h₃] at he
      rcases mem_union.mp he with h | h
      · exact ih j (hj.trans hl) e (by rw [h₁]; exact mem_insert_of_mem h)
      · exact ih l hl e (by rw [h₂]; exact mem_insert_of_mem h)

private def signedBits (C : Clause m) : Finset (Variable m × Bool) :=
  univ.filter fun l => ({l.1},l.2) ∈ C

private theorem literal_bound {σ : Type} (F : Type) [Field F] (U : Finset (σ × Bool)) :
    ∀ p ∈ StrictResPC.clause F U, p.totalDegree ≤ 1 := by
  rw [StrictResPC.clause, forall_mem_image]
  exact fun l _ => StrictResPC.literal_degree F l

/-- Keep the same falsifying assignments at every line, including the
initial clauses. The only polynomials in the disjunctions are literals. -/
theorem Refutation.literal_equations (π : Refutation (simple g) k)
    (hl : ∀ i, LiteralLine (simple g) π.line i) (F : Type) [Field F]
    {w : ℕ} (hw : 1 ≤ w) :
    ∃ D : ResPC (cliqueInputs (Positions m) F g) w k,
      ∀ i a, falsifies (D.line i) a ↔ ¬Sat a (π.line i) := by
  let line (i : Fin k) := StrictResPC.clause F (signedBits (π.line i))
  have he (i : Fin k) (a : Assignment m) : falsifies (line i) a ↔ ¬Sat a (π.line i) := by
    unfold line
    rw [StrictResPC.falsifies_clause]
    constructor
    · rintro h ⟨e,hm,hs⟩
      obtain ⟨z,b,rfl⟩ := singleton_lines hl i e hm
      exact h (z,b) (mem_filter.mpr ⟨mem_univ _,hm⟩) (by simpa [Holds,bit_inj] using hs)
    · rintro h ⟨z,b⟩ hm hb
      exact h ⟨_,(mem_filter.mp hm).2,by simpa [Holds,bit_inj] using hb⟩
  refine ⟨⟨line,?_,?_,?_⟩,he⟩
  · exact fun i p hp => (literal_bound F (signedBits (π.line i)) p hp).trans hw
  · intro i
    rcases hl i with ⟨u,v,huv,x,y,hbad,hi⟩ | ⟨j,l,hj,hl,A,B,z,_,h₁,h₂,h₃⟩
    · refine .inl ⟨forbid u v x y,(cliqueInputs_iff g _).mpr ⟨u,v,huv,x,y,hbad,rfl⟩,?_⟩
      intro a ha
      rw [eval_clause, ← hi, ite_eq_left ((he i a).mp ha)]
    · refine .inr ⟨j,l,hj.trans hl,hl,?_⟩
      intro a
      rw [he,he,he,h₁,h₂,h₃]
      exact fun ha => resolve_cover A B {z} ha
  · obtain ⟨i,hi⟩ := π.root
    exact ⟨i,fun a => (he i a).mpr (by simp [hi,Sat])⟩

/-- A resolution tree yields an equation proof of the same size over
every field, already using equations of degree at most one. -/
theorem LiteralTree.equations (h : LiteralTree (simple g) ∅ ∅ n k)
    (F : Type) [Field F] {w : ℕ} (hw : 1 ≤ w) :
    Nonempty (ResPC (cliqueInputs (Positions m) F g) w k) := by
  obtain ⟨π,hl⟩ := h.refutation
  obtain ⟨D,_⟩ := π.literal_equations hl F hw
  exact ⟨D⟩

/-- Over the binary field one product per line suffices. Its nonzero
set is exactly the falsity set of the corresponding resolution line. -/
theorem Refutation.literal_products (π : Refutation (simple g) k)
    (hl : ∀ i, LiteralLine (simple g) π.line i) {w : ℕ} (hw : 1 ≤ w) :
    ∃ P : Parity.ProductProof (Parity.cliqueLeaf g) w k,
      (∀ i, P.count i = 1) ∧ (∀ i a, P.line i a ≠ 0 ↔ ¬Sat a (π.line i)) ∧
      P.used.card ≤ k := by
  obtain ⟨D,he⟩ := π.literal_equations hl Parity.K hw
  let line (i : Fin k) : Parity.Func (Variable m) := ∏ p ∈ D.line i, booleanEval p
  have hs (i : Fin k) (a : Assignment m) : line i a ≠ 0 ↔ ¬Sat a (π.line i) := by
    unfold line
    rw [prod_apply, prod_ne_zero_iff]
    exact he i a
  have hp (i : Fin k) : Parity.IsProduct w (line i) :=
    ⟨MvPolynomial (Variable m) Parity.K,D.line i,booleanEval,
      fun p h => booleanEval_mem_rm p (D.bound i p h),rfl⟩
  have rule (i : Fin k) : Parity.cliqueLeaf g {a | line i a ≠ 0} ∨
      ∃ j l, j < i ∧ l < i ∧ ∀ a, line i a ≠ 0 → line j a ≠ 0 ∨ line l a ≠ 0 := by
    simp only [hs]
    exact (affineProof g π).rule i
  have root : ∃ i, line i = 1 := by
    obtain ⟨i,hi⟩ := π.root
    refine ⟨i,?_⟩
    funext a
    exact (show ∀ y : Parity.K, y ≠ 0 → y = 1 by decide) _
      ((hs i a).mpr (by simp [hi,Sat]))
  let P : Parity.ProductProof (Parity.cliqueLeaf g) w k :=
    ⟨fun _ => 1,fun i _ => line i,fun i _ => hp i,line,fun _ => by simp,rule,root⟩
  refine ⟨P,fun _ => rfl,hs,(card_le_card (t := univ.image line) ?_).trans ?_⟩
  · intro f hf
    obtain ⟨_,i,_,rfl⟩ := (P.mem_used f).mp hf
    exact mem_image_of_mem line (mem_univ i)
  · exact card_image_le.trans (by simp)

/-- The number of distinct nonzero products is at most the tree size. -/
theorem LiteralTree.products (h : LiteralTree (simple g) ∅ ∅ n k)
    {w : ℕ} (hw : 1 ≤ w) :
    ∃ P : Parity.ProductProof (Parity.cliqueLeaf g) w k, P.used.card ≤ k := by
  obtain ⟨π,hl⟩ := h.refutation
  obtain ⟨P,_,_,hp⟩ := π.literal_products hl hw
  exact ⟨P,hp⟩

end BinaryRamsey.Branch
