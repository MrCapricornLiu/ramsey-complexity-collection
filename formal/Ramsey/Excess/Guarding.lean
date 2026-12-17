module
public import Ramsey.Excess.Rows
public import Ramsey.Guards.Algebra
public import Ramsey.Slice.Count

/-! # Charging a repeated position to a rank loss -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open Module Submodule
open Ramsey.Guards
namespace Ramsey.Excess

open Slice (Hom)
variable {h q l : ℕ} {V I : Type}

def Gate (p : V → I) (a : V → Duo h) (D : Device h q)
    (e : I × Bool ≃ Fin q) (v : V) (i : Space h) : Prop :=
  ∀ b, D.z i (e (p v,b)) = dotProduct (a v b) (D.u i)

lemma lift_indep (U : Plane h) (S : Finset (Space h)) (u : Space h → Addr h)
    (hi : LinearIndependent K (fun i : S => u i))
    (hu : ∀ i ∈ S, u i ∈ U) : S.card ≤ finrank K U := by
  let v : S → U := fun i => ⟨u i,hu i i.property⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp U.subtype hi
  simpa using hv.fintype_card_le_finrank

lemma price_extra [DecidableEq I] (p : V → I) (a : V → Duo h) (D : Device h q)
    (e : I × Bool ≃ Fin q) (ha : Spread a l)
    (R : Finset V) (S : Finset (Space h)) (hl : R.card ≤ l)
    (hs : D.G.IsClique ↑S) (hc : ∀ v ∈ R, ∀ i ∈ S, Gate p a D e v i) :
    R.card + S.card ≤ (R.image p).card + h := by
  classical
  let A := R.image p
  have h₁ (i : A) : ∃ v ∈ R, p v = i.val := mem_image.mp i.property
  choose f hf hf' using h₁
  let B := univ.image f
  have hB : B ⊆ R := by
    intro v hv
    obtain ⟨i,-,rfl⟩ := mem_image.mp hv
    exact hf i
  have hb : B.card ≤ A.card := card_image_le.trans (by simp)
  let E := R \ B
  have hE : E.card = R.card - B.card := card_sdiff_of_subset hB
  have hsub : E ⊆ R := sdiff_subset
  let g : Fin E.card ↪ V := E.equivFin.symm.toEmbedding.trans (Embedding.subtype _)
  have hg (j : Fin E.card) : g j ∈ E := (E.equivFin.symm j).property
  let slot (j : Fin E.card) : A := ⟨p (g j),mem_image_of_mem _ (hsub (hg j))⟩
  let b (j : Fin E.card) := f (slot j)
  have hne (i j : Fin E.card) : g i ≠ b j := by
    intro hij
    exact (mem_sdiff.mp (hg i)).2 (hij ▸ mem_image_of_mem f (mem_univ (slot j)))
  have hu := D.basis S hs
  by_cases hn : E.card = 0
  · have hm := hu.fintype_card_le_finrank
    simp [Addr] at hm
    change _ ≤ A.card + _
    omega
  let v (i : Fin E.card × Bool) := (a (g i.1) - a (b i.1)) i.2
  let U : Plane h := span K (Set.range v)
  have hd : E.card < finrank K U := ha _ (by omega) (by omega) g b hne
  have hm : S.card ≤ finrank K (perp U) := by
    apply lift_indep _ _ _ hu
    intro i hi
    apply mem_perp.mpr
    intro y hy
    refine Submodule.span_induction (p:=fun x _ => dotProduct x (D.u i) = 0)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨⟨j,c⟩,rfl⟩
      change dotProduct (a (g j) c - a (b j) c) _ = 0
      have hpb : p (b j) = p (g j) := hf' (slot j)
      rw [sub_dotProduct, ← hc _ (hsub (hg j)) i hi c, ← hc _ (hf (slot j)) i hi c]
      change _ - D.z i (e (p (b j),c)) = _
      rw [hpb, sub_self]
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct,hx,hy,add_zero]
    · intro b x _ hx
      rw [smul_dotProduct,hx,smul_zero]
  rw [dim_perp] at hm
  have := dim_le U
  change _ ≤ A.card + _
  omega

/-- The cross relation is induced by two bits for each position. -/
lemma interpolate (p : V → I) (a : V → Duo h) (D : Device h q)
    (e : I × Bool ≃ Fin q) (v : I → V) (hv : ∀ i, p (v i) = i) :
    ∃ w : Fin h → Space h, (∀ i j, i ≠ j → D.G.Adj (w i) (w j)) ∧
      ∀ i j, Gate p a D e (v i) (w j) := by
  let B (j : Fin q) := a (v (e.symm j).1) (e.symm j).2
  obtain ⟨T,hT,ht,hb⟩ := D.realize B
  let f := (T.equivFinOfCardEq hT).symm
  refine ⟨fun i => f i,?_,?_⟩
  · exact fun i j hij => ht (f i).property (f j).property
      (fun he => hij (f.injective (Subtype.ext he)))
  · intro i j b
    rw [hv,hb _ (f j).property]
    simp [B]

end Ramsey.Excess
