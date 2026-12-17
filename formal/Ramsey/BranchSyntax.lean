module
public import Ramsey.Article
public import Ramsey.BranchEvent
public import Ramsey.Bridge

@[expose] public section

/-! # Binary clique CNFs and unrestricted parity resolution

The variables encode only the labels at the positions. For each increasing
pair of positions we forbid every ordered pair of nonadjacent labels,
including repeated labels. The two proof rules are those of Ramsey.Model.
-/

noncomputable section
open scoped BigOperators Classical
open Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024
variable {m n : ℕ}

namespace Branch

abbrev Variable (m : ℕ) := Position m × Fin m
abbrev Assignment (m : ℕ) := Variable m → Bool
abbrev Equation (m : ℕ) := Finset (Variable m) × Bool
abbrev Clause (m : ℕ) := Finset (Equation m)

def label (a : Assignment m) (i : Position m) : Vertex m := fun b => a (i,b)

def Holds (a : Assignment m) (e : Equation m) : Prop :=
  (∑ z ∈ e.1, bit (a z)) = bit e.2

def Sat (a : Assignment m) (C : Clause m) : Prop := ∃ e ∈ C, Holds a e

def mismatch (i : Position m) (x : Vertex m) : Clause m :=
  Finset.univ.image fun b => ({(i,b)}, !(x b))

def clause (i j : Position m) (x y : Vertex m) : Clause m :=
  mismatch i x ∪ mismatch j y

def IsInput (G : SimpleGraph (Vertex m)) (C : Clause m) : Prop :=
  ∃ i j : Position m, i < j ∧ ∃ x y : Vertex m, ¬G.Adj x y ∧ C = clause i j x y

def Unsat (G : SimpleGraph (Vertex m)) : Prop :=
  ¬∃ a : Assignment m, ∀ C, IsInput G C → Sat a C

/-- A node is an input, a semantic weakening, or a parity resolvent.
Every earlier line may be reused and the pivot may involve any bits. -/
structure Refutation (G : SimpleGraph (Vertex m)) (n : ℕ) where
  line : Fin n → Clause m
  rule : ∀ i, IsInput G (line i) ∨
    (∃ j < i, ∀ a, Sat a (line j) → Sat a (line i)) ∨
    (∃ j k, j < i ∧ k < i ∧ ∃ (A B : Clause m) (f : Finset (Variable m)),
      line j = insert (f,false) A ∧ line k = insert (f,true) B ∧ line i = A ∪ B)
  root : ∃ i, line i = ∅

theorem sat_union (a : Assignment m) (A B : Clause m) :
    Sat a (A ∪ B) ↔ Sat a A ∨ Sat a B := by
  simp only [Sat, Finset.mem_union]
  grind

theorem sat_insert (a : Assignment m) (e : Equation m) (A : Clause m) :
    Sat a (insert e A) ↔ Holds a e ∨ Sat a A := by
  simp only [Sat, Finset.mem_insert]
  grind

theorem sat_mismatch (a : Assignment m) (i : Position m) (x : Vertex m) :
    Sat a (mismatch i x) ↔ label a i ≠ x := by
  simp only [Sat, mismatch, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_,⟨b,rfl⟩,h⟩ he
    have hb : a (i,b) = x b := congrFun he b
    simp [Holds, bit_inj, hb] at h
  · intro h
    obtain ⟨b,hb⟩ := Function.ne_iff.mp h
    have he : a (i,b) = !(x b) := (by decide : ∀ u v : Bool, u ≠ v → u = !v) _ _ hb
    exact ⟨_,⟨b,rfl⟩,by simp [Holds, he]⟩

theorem sat_clause (a : Assignment m) (i j : Position m) (x y : Vertex m) :
    ¬Sat a (clause i j x y) ↔ label a i = x ∧ label a j = y := by
  simp [clause, sat_union, sat_mismatch]

/-- The selector accepts the edges of the chosen graph automatically.
The surviving clauses forbid the other pairs, including collisions. -/
theorem sat_selector (G : SimpleGraph (Vertex m)) (a : Assignment m) (v : Bool)
    (i j : Position m) (x y : Vertex m) :
    BinaryRamsey.Sat (fun z => z.elim v a) (BinaryRamsey.clause G i j x y) ↔
      (if v then G else Gᶜ).Adj x y ∨ Sat a (clause i j x y) := by
  by_cases h : x = y
  · subst y
    simp [BinaryRamsey.clause, BinaryRamsey.sat_union, BinaryRamsey.sat_mismatch,
      clause, sat_union, sat_mismatch]
    rfl
  · cases v <;>
      simp [BinaryRamsey.clause, h, BinaryRamsey.sat_insert, BinaryRamsey.holds_single,
        BinaryRamsey.sat_union, BinaryRamsey.sat_mismatch, clause, sat_union, sat_mismatch,
        SimpleGraph.compl_adj] <;> rfl

/-- The two selector faces give the CNFs for the graph and its complement. -/
theorem sat_selector_iff (G : SimpleGraph (Vertex m)) (a : Assignment m) (v : Bool) :
    (∀ C, BinaryRamsey.IsInput G C → BinaryRamsey.Sat (fun z => z.elim v a) C) ↔
      ∀ C, IsInput (if v then G else Gᶜ) C → Sat a C := by
  constructor
  · rintro h _ ⟨i,j,hij,x,y,hn,rfl⟩
    exact ((sat_selector G a v i j x y).mp (h _ ⟨i,j,hij,x,y,rfl⟩)).resolve_left hn
  · rintro h _ ⟨i,j,hij,x,y,rfl⟩
    apply (sat_selector G a v i j x y).mpr
    exact Classical.or_iff_not_imp_left.mpr fun hn => h _ ⟨i,j,hij,x,y,hn,rfl⟩

theorem sat_inputs_iff (G : SimpleGraph (Vertex m)) (a : Assignment m) :
    (∀ C, IsInput G C → Sat a C) ↔
      ∀ i j, i ≠ j → G.Adj (label a i) (label a j) := by
  constructor
  · intro h i j hij
    have ordered (u v : Position m) (huv : u < v) : G.Adj (label a u) (label a v) := by
      by_contra hn
      exact (sat_clause a u v _ _).mpr ⟨rfl,rfl⟩ (h _ ⟨u,v,huv,_,_,hn,rfl⟩)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ordered i j hlt
    · exact (ordered j i hgt).symm
  · rintro h _ ⟨i,j,hij,x,y,hn,rfl⟩
    by_contra hc
    obtain ⟨rfl,rfl⟩ := (sat_clause a i j x y).mp hc
    exact hn (h i j hij.ne)

/-- A satisfying bit assignment and a tuple of pairwise adjacent vertices
carry the same data, in either direction. -/
theorem noClique_iff_unsat (G : SimpleGraph (Vertex m)) : NoClique G ↔ Unsat G := by
  apply not_congr
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨fun z => x z.1 z.2, (sat_inputs_iff G _).mpr hx⟩
  · rintro ⟨a,ha⟩
    exact ⟨label a, (sat_inputs_iff G a).mp ha⟩

/-- Reversing the two positions and their labels preserves the polynomial. -/
theorem cliqueInputs_iff (g : RG m) {F : Type} [Field F]
    (P : MvPolynomial (Variable m) F) :
    P ∈ cliqueInputs (Positions m) F g ↔
      ∃ i j : Position m, i < j ∧ ∃ x y : Vertex m, ¬(simple g).Adj x y ∧
        P = forbid i j x y := by
  constructor
  · rintro ⟨i,j,hij,x,y,hxy,rfl⟩
    have hn : ¬(simple g).Adj x y := by simp [simple_adj, hxy]
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,x,y,hn,rfl⟩
    · exact ⟨j,i,h,y,x,fun he => hn he.symm,mul_comm _ _⟩
  · rintro ⟨i,j,hij,x,y,hn,rfl⟩
    exact ⟨i,j,hij.ne,x,y,Bool.eq_false_iff.mpr hn,rfl⟩

theorem eval_clause (F : Type) [Field F] (a : Assignment m)
    (i j : Position m) (x y : Vertex m) :
    booleanEval (forbid (F := F) i j x y) a =
      if ¬Sat a (clause i j x y) then 1 else 0 := by
  simp only [sat_clause]
  exact peval_forbid i j x y (label a)

/-- The common Boolean zeros of the algebraic inputs satisfy exactly the CNF. -/
theorem sat_cliqueInputs_iff (g : RG m) (F : Type) [Field F] (a : Assignment m) :
    (∀ P ∈ cliqueInputs (Positions m) F g, booleanEval P a = 0) ↔
      ∀ C, IsInput (simple g) C → Sat a C := by
  constructor
  · rintro h _ ⟨i,j,hij,x,y,hn,rfl⟩
    by_contra hc
    have hz := h _ ((cliqueInputs_iff g _).mpr ⟨i,j,hij,x,y,hn,rfl⟩)
    rw [eval_clause, ite_eq_left hc] at hz
    exact one_ne_zero hz
  · intro h P hP
    obtain ⟨i,j,hij,x,y,hn,rfl⟩ := (cliqueInputs_iff g P).mp hP
    rw [eval_clause, ite_eq_right (not_not.mpr (h _ ⟨i,j,hij,x,y,hn,rfl⟩))]

def falseSet (C : Clause m) : Set (Assignment m) := {a | ¬Sat a C}

/-- The affine and product proof models allow any initial support inside
one input falsity set. Their arbitrary position order gives the same family. -/
theorem cliqueLeaf_iff (g : RG m) (L : Set (Assignment m)) :
    Parity.cliqueLeaf g L ↔ ∃ C, IsInput (simple g) C ∧ L ⊆ falseSet C := by
  constructor
  · rintro ⟨i,j,hij,x,y,hxy,hL⟩
    have hn : ¬(simple g).Adj x y := by simp [simple_adj, hxy]
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨_,⟨i,j,h,x,y,hn,rfl⟩,fun a ha => (sat_clause a i j x y).mpr (hL a ha)⟩
    · exact ⟨_,⟨j,i,h,y,x,fun he => hn he.symm,rfl⟩,
        fun a ha => (sat_clause a j i y x).mpr (hL a ha).symm⟩
  · rintro ⟨_,⟨i,j,hij,x,y,hn,rfl⟩,hL⟩
    exact ⟨i,j,hij.ne,x,y,Bool.eq_false_iff.mpr hn,
      fun a ha => (sat_clause a i j x y).mp (hL ha)⟩

/-- If three points falsify a parity equation, their sum also falsifies it. -/
theorem falseSet_flat (C : Clause m) : Parity.Flat (falseSet C) := by
  intro a ha b hb c hc
  rintro ⟨e,he,h⟩
  have hsum : ∀ x y z : Bool, bit (xor (xor x y) z) = bit x + bit y + bit z := by decide
  have hne : ∀ x y z t : ZMod 2, x ≠ t → y ≠ t → z ≠ t → x + y + z ≠ t := by decide
  unfold Holds at h
  simp only [Parity.triple, hsum, Finset.sum_add_distrib] at h
  exact hne _ _ _ _ (fun ht => ha ⟨e,he,ht⟩) (fun ht => hb ⟨e,he,ht⟩)
    (fun ht => hc ⟨e,he,ht⟩) h

theorem resolve_cover (A B : Clause m) (f : Finset (Variable m)) :
    falseSet (A ∪ B) ⊆ falseSet (insert (f,false) A) ∪ falseSet (insert (f,true) B) := by
  intro a h
  have h' := (not_congr (sat_union a A B)).mp h
  have hsplit : ¬Holds a (f,false) ∨ ¬Holds a (f,true) := by
    by_cases hf : Holds a (f,false)
    · exact .inr fun ht => (by decide : bit false ≠ bit true) (hf.symm.trans ht)
    · exact .inl hf
  simp only [Set.mem_union, falseSet, Set.mem_ofPred_eq, sat_insert]
  tauto

/-- The same topological order and node count work on the label cube. -/
def affineProof (g : RG m) (π : Refutation (simple g) n) :
    Parity.Refutation (Parity.cliqueLeaf g) n where
  line i := falseSet (π.line i)
  flat i := falseSet_flat _
  rule i := by
    rcases π.rule i with h | ⟨j,hj,hw⟩ | ⟨j,k,hj,hk,A,B,f,h₁,h₂,h₃⟩
    · exact .inl ((cliqueLeaf_iff g _).mpr ⟨_,h,Set.Subset.rfl⟩)
    · exact .inr ⟨j,j,hj,hj,fun a ha => Or.inl (fun h => ha (hw a h))⟩
    · right
      refine ⟨j,k,hj,hk,?_⟩
      rw [h₁,h₂,h₃]
      exact resolve_cover _ _ _
  root := by
    obtain ⟨i,hi⟩ := π.root
    exact ⟨i,by simp [hi, falseSet, Sat]⟩

/-- Each semantic node is exactly the falsity set of the corresponding clause. -/
theorem affineProof_lines (g : RG m) (π : Refutation (simple g) n) :
    ∃ D : Parity.Refutation (Parity.cliqueLeaf g) n, ∀ i, D.line i = falseSet (π.line i) :=
  ⟨affineProof g π,fun _ => rfl⟩

/-- Keep all earlier bounds and include the CNF, the two syntactic rules,
and the count of distinct nonzero products used throughout the proof. -/
def Bounds (G : SimpleGraph (Vertex m)) : Prop :=
  BranchBounds G ∧ Unsat G ∧
  (∀ n, Refutation G n → Real.exp ((m:ℝ)^2 / 2^45) ≤ n) ∧
  ∀ g : RG m, simple g = G → 2^73 ≤ m → ∀ w n, 1 ≤ w →
    ∀ π : Parity.ProductProof (Parity.cliqueLeaf g) w n,
      (w ≤ m → Real.exp ((m:ℝ)^2 / ((w:ℝ) * 2^(72+77*w))) ≤ 4*(π.used.card:ℝ)) ∧
      (2^(156*w) ≤ m → Real.exp ((m:ℝ)*Real.sqrt m / 2^72) ≤ 4*(π.used.card:ℝ))

end Branch

/-- A graph passing the branch bounds has no short two-rule refutation. -/
theorem BranchBounds.node_bound {G : SimpleGraph (Vertex m)} (h : BranchBounds G)
    (π : Branch.Refutation G n) : Real.exp ((m:ℝ)^2 / 2^45) ≤ n := by
  obtain ⟨g,rfl⟩ := representative G
  exact (h.2.2 g rfl).2.1 n (Branch.affineProof g π)

theorem BranchBounds.syntax {G : SimpleGraph (Vertex m)} (h : BranchBounds G) :
    Branch.Bounds G := by
  refine ⟨h,(Branch.noClique_iff_unsat G).mp h.1,fun _ π => h.node_bound π,?_⟩
  intro g hg hm w n hw π
  obtain ⟨D,_⟩ := π.dictionary
  exact (h.2.2 g hg).2.2 hm w _ n hw D

/-- Both ordinary clique CNFs satisfy all these lower bounds on the
same event, simultaneously for every labeling of the sampled graph. -/
theorem both_cliques_syntax (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬∀ u : Equiv.Perm (Vertex m),
      Branch.Bounds (reindex u G) ∧ Branch.Bounds (reindex u Gᶜ))) ≤ 3*(1/2:ℝ)^m := by
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_) (both_cliques hm)
  exact fun h hg => h (fun u => ⟨(hg u).1.syntax,(hg u).2.syntax⟩)

end BinaryRamsey
