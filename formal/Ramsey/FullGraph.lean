module
public import Ramsey.Amplification
public import Ramsey.SimpleModel

@[expose] public section

/-! # Detection does not imply the Ramsey property -/

noncomputable section
open Function
namespace Ramsey

/-- Every test with distinct prefixes passes on the complete graph,
including when there is a full transversal clique. -/
theorem tested_complete {m a b : ℕ} {g : RG m} (hg : simple g = ⊤)
    (F : Type) [Field F] (e : Fin a ⊕ Fin b ≃ Fin m)
    (p : Positions m → Vert a) (hp : Injective p) : Tested F e p g := by
  let H := sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) g)
  have hall (S : Finset (Positions m)) (x : Positions m → Vert b) : H.K S x := by
    refine ⟨fun _ _ => trivial, ?_⟩
    intro i _ j _ hij
    let u := embedLabel e p i (x i)
    let v := embedLabel e p j (x j)
    have hne : u ≠ v := fun h => hij (congrArg Prod.fst (embed_inj e p hp
      (show uncurry (embedLabel e p) (i,x i) = uncurry (embedLabel e p) (j,x j) from h)))
    have he : edge g u v = true := by rw [← simple_adj, hg, SimpleGraph.top_adj]; exact hne
    change g u v ≠ g v u
    intro heq
    simp [edge, heq] at he
  have hz (S : Finset (Positions m)) : vanish F (H.K S) = ⊥ := by
    apply le_bot_iff.mp
    intro f hf
    have he : f = 0 := funext fun x => hf x (hall S x)
    rw [he]
    exact Submodule.zero_mem _
  intro S _ i _ J _
  change Detects _ H S i J
  rw [Detects, hz, hz]
  exact inf_le_right

end Ramsey
