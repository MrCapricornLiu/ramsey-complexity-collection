module
public import Ramsey.AdaptiveCode.UniformGoal
public import Ramsey.AdaptiveCode.SchemeGraph

/-! # From symbolic row generators to arbitrary row spaces

An injection labels disjoint lists by row, chunk and coordinate. One scalar
parameter per label and basis vector suffices for all trials using those
lists. Each trial stacks the pulled-back bases together with the constant.
-/
@[expose] public section
noncomputable section
open Module Function
open scoped Classical
namespace Ramsey.AdaptiveCode

abbrev RowLabel (k B : ℕ) (J : Type) := Fin k × Fin (k * B) × J
abbrev RowParameter (k B w : ℕ) (J : Type) := RowLabel k B J × Fin w
abbrev StackedRow (k w : ℕ) := Option (Fin k × Fin w)

variable {k B w q : ℕ} {J V X F : Type}

/-- The column at x consists of a constant and one parameter for each
generator in each row. Repeated labels across trials reuse the parameter. -/
def stack (k w : ℕ) (J : Type) (t : Fin B × Fin B) (g : StackedRow k w) (x : J) :
    MvPolynomial (RowParameter k B w J) ℤ :=
  match g with
  | none => 1
  | some (i, j) => MvPolynomial.X ((i, affineIndex t i, x), j)

theorem stack_entry (k w : ℕ) (J : Type) (t : Fin B × Fin B) (g : StackedRow k w) (x : J) :
    RankEntry (stack k w J t g x) := by
  rcases g with _ | ⟨i, j⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- A fixed labeling fails if some single specialization defeats every trial. -/
def Missed (R : V → V → Prop) (a : RowLabel k B J ↪ V) (X : Type) (w q : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (z : RowParameter k B w J → F),
    ∀ t, ¬ OK (cross R (affineChunks a t)) (stack k w J t) X F z q

private theorem label_lists [Fintype J] (S : Fin k → Finset V)
    (hs : ∀ i, (S i).card = k * B * Fintype.card J)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ a : RowLabel k B J ↪ V, ∀ i u x, a (i, u, x) ∈ S i := by
  let e (i : Fin k) : (Fin (k * B) × J) ≃ S i :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hs])
  let f (p : RowLabel k B J) := (e p.1 p.2).val
  have hf : Injective f := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    change (e i u).val = (e j v).val at h
    have hij : i = j := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd i j hn) (e i u).property (h.symm ▸ (e j v).property)
    subst j
    exact Prod.ext rfl ((e i).injective (Subtype.ext h))
  exact ⟨⟨f, hf⟩, fun i u x => (e i (u, x)).property⟩

private theorem padded_rows [Fintype V] [Field F] (W : Submodule F (V → F))
    (h : finrank F W ≤ w) :
    ∃ g : Fin w → V → F, W ≤ Submodule.span F (Set.range g) := by
  let b := Module.finBasis F W
  let g (j : Fin w) : V → F := if hj : j.val < finrank F W then (b ⟨j.val, hj⟩).val else 0
  let Y := Submodule.span F (Set.range g)
  have htop : ⊤ ≤ Y.comap W.subtype := by
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨Fin.castLE h j, ?_⟩
    simp [g, j.isLt]
  exact ⟨g, fun f hf => htop (show (⟨f, hf⟩ : W) ∈ ⊤ from trivial)⟩

private def pull (F : Type) [Field F] (p : X → V) : (V → F) →ₗ[F] (X → F) where
  toFun g x := g (p x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem family_eq {ι : Type} {G H : Family ι X}
    (h : ∀ S x, G.K S x ↔ H.K S x) : G = H := by
  cases G
  cases H
  congr 1
  exact funext fun S => funext fun x => propext (h S x)

/-- The successful labeling supplies a common regular code. The chosen
vertices are distinct even across rows. -/
theorem good_of_unmissed [Fintype J] [Fintype V] [Field F] {R : V → V → Prop}
    (hn : ∀ a : RowLabel k B J ↪ V, ¬ Missed R a X w q)
    (S : Fin k → Finset V) (hs : ∀ i, (S i).card = k * B * Fintype.card J)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (W : Fin k → Submodule F (V → F)) (hw : ∀ i, finrank F (W i) ≤ w) :
    ∃ (P : Fin k → X → V) (U : Submodule F (X → F)),
      (∀ i x, P i x ∈ S i) ∧ Injective (uncurry P) ∧ Good R P W U q := by
  obtain ⟨a, ha⟩ := label_lists S hs hd
  choose g hg using fun i => padded_rows (W i) (hw i)
  let z (s : RowParameter k B w J) := g s.1.1 s.2 (a s.1)
  have ht : ∃ t, OK (cross R (affineChunks a t)) (stack k w J t) X F z q := by
    by_contra! bad
    exact hn a ⟨F, inferInstance, z, bad⟩
  obtain ⟨t, e, hreg⟩ := ht
  let d := affineChunks a t
  let P (i : Fin k) (x : X) := d i (e x)
  let U := code (fun g x => stack k w J t g (e x)) F z
  refine ⟨P, U, fun i x => ha i (affineIndex t i) (e x), ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have h' : (i, e x) = (j, e y) := (affineChunks_packing a).injective t
      (a₁ := (i, e x)) (a₂ := (j, e y)) h
    exact Prod.ext (Prod.mk.inj h').1 (e.injective (Prod.mk.inj h').2)
  · refine Submodule.subset_span ⟨none, ?_⟩
    funext x
    simp [stack]
  · intro i
    suffices h : W i ≤ U.comap (pull F (P i)) from fun _ hf => h hf
    refine (hg i).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨some (i, j), ?_⟩
    funext x
    simp [stack, z, P, d, affineChunks, pull]
  · have he : chunkFamily (cross R d) e = inside R P :=
      family_eq (chunkFamily_cross R d e)
    rw [← he]
    exact hreg

end Ramsey.AdaptiveCode
