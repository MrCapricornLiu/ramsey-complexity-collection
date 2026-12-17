module
public import Ramsey.MainTheorem
public import Ramsey.Products

@[expose] public section

/-! # The unedited bounds in the measures used by the manuscript

The statement counts the actual nodes in the two-rule model and the
distinct nonzero product functions occurring anywhere in a proof.
All the quantifiers following the random graph are simultaneous. -/

noncomputable section
open scoped BigOperators Classical
open Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024
variable {m : ℕ}

/-- Every labeled simple graph has a representative bit matrix. -/
theorem representative (G : SimpleGraph (Vertex m)) : ∃ g : RG m, simple g = G := by
  let e := Fintype.equivFin (Vertex m)
  refine ⟨fun u v => decide (e u < e v ∧ G.Adj u v), ?_⟩
  ext u v
  rw [simple_adj]
  rcases lt_trichotomy (e u) (e v) with h | h | h
  · simp [edge,h,not_lt.mpr h.le]
  · obtain rfl := e.injective h
    simp [edge]
  · simp [edge,h,not_lt.mpr h.le,G.adj_comm]

/-- A full-assignment upper bound and the two lower bounds with
the chosen presentations of the lines, including repeated terms. -/
def ActualProducts (m a : ℕ) (g : RG m) : Prop :=
  (∃ n, n+1 = 3*2^(3*m*m+1) ∧ ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) a n,
    π.used.card ≤ n) ∧
  ∀ n, ∀ π : Parity.ProductProof (Parity.leaf (Positions m) g) a n,
    (a ≤ m → Real.exp ((m:ℝ)^2 / ((a:ℝ) * 2^(72+77*a))) ≤ 4*(π.used.card:ℝ)) ∧
    (2^(156*a) ≤ m → Real.exp ((m:ℝ)*Real.sqrt m / 2^72) ≤ 4*(π.used.card:ℝ))

def Article (G : SimpleGraph (Vertex m)) : Prop :=
  Unsat G ∧
  (∃ n, n+1 = 3*2^(3*m*m+1) ∧ Nonempty (Refutation G n)) ∧
  (∀ n, Refutation G n → Real.exp ((m:ℝ)^2/2^45) ≤ n) ∧
  FieldBounds G ∧
  ∀ g : RG m, simple g = G →
    (∀ (F : Type) [Field F], PC (ramseyInputs (Positions m) F g) (3*m*m+1) 1 ∧
      ∀ D, PC (ramseyInputs (Positions m) F g) D 1 → threshold (m/8) ≤ D) ∧
    (∀ n, Parity.Refutation (Parity.leaf (Positions m) g) n → Real.exp ((m:ℝ)^2/2^45) ≤ n) ∧
    (2^73 ≤ m → ∀ a, 1 ≤ a → ActualProducts m a g)

theorem article_of_bounds {G : SimpleGraph (Vertex m)}
    (hc : CompleteBounds G) (hw : WideAll (m/8) G) (hf : FieldBounds G) :
    Article G := by
  refine ⟨hc.1.1,hc.2.1,?_,hf,?_⟩
  · obtain ⟨g,rfl⟩ := representative G
    exact fun n π => (hc.2.2 g rfl).2 n (affineProof g π)
  intro g hg
  have hu : Unsat (simple g) := hg.symm ▸ hc.1.1
  obtain ⟨hpc,ha⟩ := hc.2.2 g hg
  refine ⟨fun F _ => ⟨hu.pc_complete F g,fun D π => le_of_not_gt fun h => hpc F D h π⟩,ha,?_⟩
  intro hm a h
  constructor
  · obtain ⟨n,hn,⟨π⟩⟩ := hu.depth_complete g h
    obtain ⟨P,_,hp⟩ := π.products
    exact ⟨n,hn,P,hp⟩
  · intro n π
    obtain ⟨D,_⟩ := π.dictionary
    exact ⟨fun h' => (hw g hg).explicit hm h h' D, fun h' => (hw g hg).growing hm h h' D⟩

/-- Joint finite statement for the binary Ramsey formula. -/
theorem article (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬∀ u : Equiv.Perm (Vertex m),
      Article (reindex u G))) ≤ 2*(1/2:ℝ)^m := by
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_) (simultaneous_fields hm)
  exact fun h hg => h (fun u => article_of_bounds (hg u).1 (hg u).2.1 (hg u).2.2)

end BinaryRamsey
