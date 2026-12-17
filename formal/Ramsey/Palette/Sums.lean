module
public import Ramsey.Palette.Layers

@[expose] public section

/-! # A single restricted sum-of-indicators argument for both models -/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

variable {g : RG m} {e : Fin b ⊕ Fin a ≃ Fin m} {σ : Vert a → Vert d}

open Parity Blocks MvPolynomial
variable {w t k l : ℕ} {z : ℝ}

/-- Restrict via the very same assignment map as in the equation simulation. -/
def project (e : Fin b ⊕ Fin a ≃ Fin m) :
    Func (Free m m) →ₗ[K] (Cube (Positions m) (Fin a) → K) where
  toFun f x := f (restricted (fixBits (F := K) e) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_layer {f : Func (Free m m)} (hf : f ∈ V _ w) :
    project e f ∈ layer (Positions m) (Fin a) K w := by
  obtain ⟨p,hp,rfl⟩ := V_rep hf
  have hd : ∀ z, (fixBits (F := K) e z).totalDegree ≤ 1 := by
    intro z
    rcases fixBits_pin (F := K) e z with h | h | ⟨v,h⟩ <;> simp [h]
  exact ⟨bind₁ (fixBits e) p,(totalDegree_bind₁_le _ hd p).trans hp,
    funext fun x => (eval_pin (fixBits_pin e) p x).symm⟩

private theorem indicator_congr {P Q : Prop} {dp : Decidable P} {dq : Decidable Q} (h : P ↔ Q) :
    @ite K P dp 1 0 = @ite K Q dq 1 0 := by
  cases propext h
  have := Subsingleton.elim dp dq
  cases this
  rfl

theorem project_test (e : Fin b ⊕ Fin a ≃ Fin m) (A : Parity.Space (Free m m)) :
    project e (zeroTest A) = Blocks.indicator (A.map (project e)) := by
  funext x
  have he : (∀ f ∈ A, project e f x = 0) ↔ ∀ g ∈ A.map (project e), g x = 0 := by
    constructor
    · rintro h _ ⟨f,hf,rfl⟩
      exact h f hf
    · exact fun h f hf => h _ ⟨f,hf,rfl⟩
  change zeroTest A (restricted (fixBits (F := K) e) x) = _
  unfold zeroTest Blocks.indicator
  apply indicator_congr
  exact he

def restrictSums (e : Fin b ⊕ Fin a ≃ Fin m) (π : DepthFour (cliqueLeaf g) w l n) :
    SumProof K (starts (fixBits e) (cliqueInputs (Positions m) K g)) w l n where
  atom i := (π.atom i).map (project e)
  bound i := Submodule.map_le_iff_le_comap.mpr fun _ hf => project_layer (π.bound i hf)
  line i := project e (π.line i)
  shape i := by
    let T := Submodule.span K (Set.range fun j => Blocks.indicator ((π.atom j).map (project e)))
    suffices Submodule.span K (Set.range fun j => zeroTest (π.atom j)) ≤
        T.comap (project e) from this (π.shape i)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j,(project_test e _).symm⟩
  rule i := by
    rcases π.rule i with h | ⟨j,k,hj,hk,hc⟩
    · obtain ⟨C,hh,hl⟩ := (Branch.cliqueLeaf_iff g _).mp h
      obtain ⟨u,v,hu,x,y,hn,rfl⟩ := hh
      refine .inl ⟨_, (Branch.cliqueInputs_iff g _).mpr ⟨u,v,hu,x,y,hn,rfl⟩,?_⟩
      intro z hz
      rw [← eval_pin (fixBits_pin e), Branch.eval_clause]
      exact ite_eq_left (hl hz)
    exact .inr ⟨j,k,hj,hk,fun x hx => hc _ hx⟩
  root := by
    obtain ⟨i,hi⟩ := π.root
    exact ⟨i,by rw [hi]; rfl⟩

end Ramsey.Palette
