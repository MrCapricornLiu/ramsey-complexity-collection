module
public import Ramsey.Prune.Leaves
public import Ramsey.CellDag.Averages

/-! # Transferring a fixed block sample to one simple graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open Signed (BitKey Side xkey)

variable {m n r : ℕ}

abbrev Up (r n : ℕ) := {z : BitKey r n // z.1 < z.2}

def upKey (r n : ℕ) : Up r n ↪ BitKey r n :=
  ⟨Subtype.val,Subtype.val_injective⟩

def pullKey (a : Signed.Vertex r n ↪ Vert m) (i : Up r n) :=
  (a i.val.1,a i.val.2)

theorem pullKey_inj (a : Signed.Vertex r n ↪ Vert m) : Injective (pullKey a) := by
  intro i j h
  exact Subtype.ext (Prod.ext (a.injective (congrArg Prod.fst h))
    (a.injective (congrArg Prod.snd h)))

theorem pullKey_ne (a : Signed.Vertex r n ↪ Vert m) (i j : Up r n)
    (h : pullKey a j = (pullKey a i).swap) : False := by
  have h₁ : j.val.1 = i.val.2 := a.injective (congrArg Prod.fst h)
  have h₂ : j.val.2 = i.val.1 := a.injective (congrArg Prod.snd h)
  exact i.property.not_ge (by rw [← h₁,← h₂];exact j.property.le)

theorem restrict_mean {I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I] [dZ : DecidableEq Z]
    (e : I ↪ Z) (f : (I → Bool) → ℝ) :
    (𝔼 x : Z → Bool, f (x ∘ e)) = 𝔼 b, f b := by
  have h := Guards.avg_restrict e f
  rw [Subsingleton.elim (fun a b : Z => Classical.propDecidable (a=b)) dZ] at h
  exact h

def sample (a : Signed.Vertex r n ↪ Vert m) (g : RG m) : Up r n → Bool :=
  CellDag.readEdge g ∘ pullKey a

theorem sample_mean (a : Signed.Vertex r n ↪ Vert m) (f : (Up r n → Bool) → ℝ) :
    (𝔼 g, f (sample a g)) = 𝔼 ω : Signed.Bits r n, f (ω ∘ upKey r n) :=
  (CellDag.word_uniform (pullKey_inj a) (fun i j h => (pullKey_ne a i j h).elim) f).trans
    (restrict_mean (upKey r n) f).symm

def labels (a : Signed.Vertex (3*m) n ↪ Vert m) : Label m n :=
  fun i x => a (Signed.left i x)

theorem model_of_sample (a : Signed.Vertex (3*m) n ↪ Vert m) (g : RG m)
    (ω : Signed.Bits (3*m) n) (h : sample a g = ω ∘ upKey _ _) :
    Model (simple g) ω (labels a) := by
  intro i j hij x y
  let z : Up (3*m) n := ⟨xkey (i,j) (x,y), Signed.left_lt hij x y⟩
  have hz : (pullKey a z).1 ≠ (pullKey a z).2 := a.injective.ne z.property.ne
  have ht := congrFun h z
  rw [sample,comp_apply,CellDag.readEdge,ite_eq_right hz] at ht
  rw [simple_adj]
  exact iff_of_eq (congrArg (· = true) ht)

theorem transfer (a : Signed.Vertex (3*m) n ↪ Vert m) (P : Signed.Bits (3*m) n → Prop)
    (Q : SimpleGraph (Vert m) → Prop)
    (h : ∀ g ω, P ω → Model (simple g) ω (labels a) → Q (simple g)) :
    (𝔼 G, flag (¬Q G)) ≤ 𝔼 ω, Guards.mark (¬P ω) := by
  let R := fun z => ∃ ω, P ω ∧ z = ω ∘ upKey (3*m) n
  rw [← expect_simple]
  refine le_trans (b:=𝔼 g, flag (¬R (sample a g))) ?_ ?_
  · apply expect_le_expect
    intro g _
    apply flag_mono
    rintro bad ⟨ω,hω,he⟩
    exact bad (h g ω hω (model_of_sample a g ω he))
  rw [sample_mean a (fun z => flag (¬R z))]
  apply expect_le_expect
  intro ω _
  exact Guards.mark_mono (fun h hp => h ⟨ω,hp,rfl⟩)

theorem space (h : 2*r*n ≤ 2^m) : Nonempty (Signed.Vertex r n ↪ Vert m) := by
  apply Embedding.nonempty_of_card_le
  rw [show Fintype.card (Vert m) = 2^m by simp [Vert]]
  rw [Fintype.card_congr (toLex : Fin (r+r) × Fin n ≃ Signed.Vertex r n).symm]
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← two_mul]
  exact h

end Ramsey.Prune
