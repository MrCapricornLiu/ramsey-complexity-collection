module
public import Ramsey.Signed.Goal
public import Ramsey.Slice.Count

/-! # Witnesses for missing cross edges -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open Ramsey.Signed
open Ramsey.Slice (Hom)
namespace Ramsey.Excess

variable {r n : ℕ}

/-- Glue using a given bipartite relation. -/
def link {U V : Type} (A : SimpleGraph U) (B : SimpleGraph V)
    (C : U → V → Prop) : U ⊕ V → U ⊕ V → Prop
  | .inl x, .inl y => A.Adj x y
  | .inr x, .inr y => B.Adj x y
  | .inl x, .inr y => C x y
  | .inr x, .inl y => C y x

def glue {U V : Type} (A : SimpleGraph U) (B : SimpleGraph V)
    (C : U → V → Prop) : SimpleGraph (U ⊕ V) where
  Adj := link A B C
  symm := ⟨by
    rintro (x|x) (y|y) h
    · exact A.symm.symm _ _ h
    · exact h
    · exact h
    · exact B.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (x|x)
    · exact A.loopless.irrefl _
    · exact B.loopless.irrefl _⟩

abbrev W (G : SimpleGraph (Vertex r n)) :=
  {v : (Fin r × Fin n) × (Fin r × Fin n) //
    ¬G.Adj (left v.1.1 v.1.2) (right v.2.1 v.2.2)}

abbrev Panel (G : SimpleGraph (Vertex r n)) := Vertex r n ⊕ W G
abbrev Sites (r : ℕ) := Fin (r+r) ⊕ Unit

variable {G : SimpleGraph (Vertex r n)}

def loc (v : Vertex r n) := (ofLex v).1
def site : Panel G → Sites r
  | .inl v => .inl (loc v)
  | .inr _ => .inr ()

def tie (v : Vertex r n) (w : W G) : Prop :=
  (loc v = Fin.castAdd r w.val.1.1 → v = left w.val.1.1 w.val.1.2) ∧
  (loc v = Fin.natAdd r w.val.2.1 → v = right w.val.2.1 w.val.2.2)

lemma sep (i j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd r j :=
  fun h => by have := congrArg Fin.val h; simp at this; omega

lemma site_omitted (H : SimpleGraph (W G)) {S : Finset (Panel G)}
    (hS : Hom (glue G H tie).Adj S true) :
    (S.image site).card < Fintype.card (Sites r) := by
  rw [card_lt_iff_ne_univ]
  intro h
  have every (p : Sites r) : ∃ v ∈ S, site v = p := mem_image.mp (h ▸ mem_univ p)
  obtain ⟨v,hv,he⟩ := every (.inr ())
  obtain ⟨w,rfl⟩ : ∃ w, v = Sum.inr w := by
    cases v with
    | inl _ => contradiction
    | inr _ => exact ⟨_,rfl⟩
  have data (p : Fin (r+r)) : ∃ u ∈ S.toLeft, loc u = p := by
    obtain ⟨u,hu,he'⟩ := every (.inl p)
    cases u with
    | inl u => exact ⟨u,mem_toLeft.mpr hu,Sum.inl.inj he'⟩
    | inr _ => contradiction
  obtain ⟨x,hx,ex⟩ := data (Fin.castAdd r w.val.1.1)
  obtain ⟨y,hy,ey⟩ := data (Fin.natAdd r w.val.2.1)
  have hw : w ∈ S.toRight := mem_toRight.mpr hv
  have he₁ := (show tie x w from hS.cross hx hw).1 ex
  have he₂ := (show tie y w from hS.cross hy hw).2 ey
  have hxy : G.Adj x y := hS.left.positive hx hy fun h' =>
    sep _ _ (ex.symm.trans ((congrArg loc h').trans ey))
  exact w.property (he₁ ▸ he₂ ▸ hxy)

def play (w : W G) (X Y : Side r n) : Sites r → Panel G :=
  Sum.elim (Fin.addCases (motive:=fun _ => Panel G)
    (fun i => Sum.inl (left i (X i))) (fun i => Sum.inl (right i (Y i)))) (fun _ => Sum.inr w)

lemma play_site (w : W G) (X Y : Side r n) (p : Sites r) :
    site (play w X Y p) = p := by
  rcases p with i|⟨⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> 
      simp only [play,Sum.elim_inl, Fin.addCases_left,Fin.addCases_right] <;> rfl
  rfl

lemma w_tie (w : W G) (X Y : Side r n)
    (hx : X w.val.1.1 = w.val.1.2) (hy : Y w.val.2.1 = w.val.2.2) :
    (∀ i, tie (left i (X i)) w) ∧ (∀ i, tie (right i (Y i)) w) := by
  constructor
  · intro i
    refine ⟨fun h => ?_,fun h => (sep _ _ h).elim⟩
    have he : i = w.val.1.1 := Fin.castAdd_injective _ _ h
    rw [he,hx]
  · intro i
    refine ⟨fun h => (sep _ _ h.symm).elim,fun h => ?_⟩
    have he : i = w.val.2.1 := Fin.natAdd_injective _ _ h
    rw [he,hy]

end Ramsey.Excess
