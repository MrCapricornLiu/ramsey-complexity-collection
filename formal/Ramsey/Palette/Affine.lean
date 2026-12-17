module
public import Ramsey.Palette.Restriction

@[expose] public section

/-! # Restricting every line of a two-premise affine refutation -/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

variable {g : RG m} {e : Fin b ⊕ Fin a ≃ Fin m} {σ : Vert a → Vert d}

open Parity

abbrev Free (m a : ℕ) := Positions m × Fin a

def expand (e : Fin b ⊕ Fin a ≃ Fin m) (w : Point (Free m a)) : Point (Free m m) :=
  fun z => concat e (fun _ => false) (fun j => w (z.1,j)) z.2

theorem expand_triple (e : Fin b ⊕ Fin a ≃ Fin m) (u v w : Point (Free m a)) :
    expand e (triple u v w) = triple (expand e u) (expand e v) (expand e w) := by
  funext z
  rcases z with ⟨i,j⟩
  simp only [expand, triple, concat]
  cases e.symm j <;> rfl

def PairLeaf (σ : Vert a → Vert d) (L : Set (Point (Free m a))) : Prop :=
  ∃ i j : Positions m, i ≠ j ∧ ∃ x y : Vert a, σ x = σ y ∧
    ∀ w ∈ L, (fun u => w (i,u)) = x ∧ (fun v => w (j,v)) = y

theorem Section.leaf (h : Section e σ g) {L : Set (Point (Free m m))}
    (hl : cliqueLeaf g L) : PairLeaf σ (expand e ⁻¹' L) := by
  obtain ⟨i,j,hij,x,y,hn,he⟩ := hl
  refine ⟨i,j,hij,?_⟩
  rcases (expand e ⁻¹' L).eq_empty_or_nonempty with h₀ | ⟨w,hw⟩
  · exact ⟨fun _ => false,fun _ => false,rfl,by simp [h₀]⟩
  have hm := he _ hw
  let u := fun t => w (i,t)
  let v := fun t => w (j,t)
  have hx : concat e (fun _ => false) u = x := hm.1
  have hy : concat e (fun _ => false) v = y := hm.2
  refine ⟨u,v,h.collision (by rwa [hx,hy]),?_⟩
  intro w' hw'
  obtain ⟨hu,hv⟩ := he _ hw'
  change concat e _ (fun t => w' (i,t)) = x at hu
  change concat e _ (fun t => w' (j,t)) = y at hv
  exact ⟨by simpa only [concat_suf] using congrArg (suf e) (hu.trans hx.symm),
    by simpa only [concat_suf] using congrArg (suf e) (hv.trans hy.symm)⟩

/-- Inverse images under the subcube embedding preserve the whole DAG,
including covering inferences and the root. -/
def Section.restrictProof (h : Section e σ g) (π : Parity.Refutation (cliqueLeaf g) n) :
    Parity.Refutation (PairLeaf (m := m) σ) n where
  line i := expand e ⁻¹' π.line i
  flat i := by
    intro u hu v hv w hw
    rw [Set.mem_preimage, expand_triple]
    exact π.flat i _ hu _ hv _ hw
  rule i := by
    rcases π.rule i with hl | ⟨j,k,hj,hk,hc⟩
    · exact .inl (h.leaf hl)
    · exact .inr ⟨j,k,hj,hk,fun _ hw => hc hw⟩
  root := by
    obtain ⟨i,hi⟩ := π.root
    exact ⟨i,by simp [hi]⟩

/-- Rebracket a function as an array indexed by the names. -/
def asArray : Func (Free m a) →ₗ[K] Arr (Positions m) (Vert a) K where
  toFun f w := f (uncurry w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def barrier (m : ℕ) (σ : Vert a → Vert d) (r : ℕ) : Space (Free m a) :=
  (idealSpace (rm K (a/32)) (board σ Finset.univ) (r-1)).comap asArray

theorem asArray_layer {D : ℕ} {f : Func (Free m a)} (hf : f ∈ V _ D) :
    asArray f ∈ Blocks.layer (Positions m) (Fin a) K D := by
  obtain ⟨p,hp,rfl⟩ := V_rep hf
  exact ⟨p,hp,rfl⟩

theorem stable (hσ : Rich σ (rm K (a/32))) (hr : 1 ≤ r) (hc : 2*r ≤ 2^d+1)
    {D : ℕ} (hd : D < r*(a/32+1)) : Stable (barrier m σ r) D := by
  intro k hk f hf hi z
  exact Blocks.ideal_absorbs hr hd (regular_board hσ hc)
    (asArray_layer hf) (asArray_layer (coord_V z)) hi hk

theorem proper (hσ : Rich σ (rm K (a/32))) (hc : 2*r ≤ 2^d+1) :
    1 ∉ barrier m σ r :=
  const_not_ideal (r := r-1) (fun S hs => regular_board hσ hc S (hs.trans (Nat.sub_le _ _)))

end Ramsey.Palette
