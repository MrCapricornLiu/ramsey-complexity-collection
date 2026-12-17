module
public import Ramsey.CliqueLift.Blocks

/-! # Directed differences and the two-sided prediction rule -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueLift

variable {V : Type} {k q p B j D s M : ℕ} {U : Finset (Fin k)}
    {A : Blocks k q p B j D U V} {i l : Fin D}

/-- Read one encoded fine label from each selected colour. -/
def word (T : Stage k q p B j U V) (a : Fin s ↪ Fin k)
    (code : Fin (j+1) × Fin B ↪ Fin M) (x : V) (t : Fin s) : Fin M :=
  code (T.label (a t) x)

def Hit (T : Stage k q p B j U V) (a : Fin s ↪ Fin k)
    (code : Fin (j+1) × Fin B ↪ Fin M) (x : V) (z : Fin s → Fin M) (c : Fin k) : Prop :=
  ∃ t, a t = c ∧ word T a code x t = z t

/-- Distinct coordinates of one directed difference have distinct colours. -/
theorem Hit.equal {T : Stage k q p B j U V} {a : Fin s ↪ Fin k}
    {code : Fin (j+1) × Fin B ↪ Fin M} {x y : V} {z : Fin s → Fin M} {c : Fin k}
    (h : Hit T a code x z c) (h' : Hit T a code y z c) :
    T.label c x = T.label c y := by
  obtain ⟨t,rfl,ht⟩ := h
  obtain ⟨u,hu,hu'⟩ := h'
  obtain rfl := a.injective hu
  exact code.injective (ht.trans hu'.symm)

theorem predict (cover : Cover M s) (code : Fin (j+1) × Fin B ↪ Fin M)
    (a b : Fin s ↪ Fin k) (ha : ∀ t, a t ∈ A.active i \ A.active l)
    (hb : ∀ t, b t ∈ A.active l \ A.active i) : Nonempty (Between A i l) := by
  obtain ⟨f,g,h⟩ := cover
  let X := word (A.child i) a code
  let Y := word (A.child l) b code
  let left (x y : V) (c : Fin k) := Hit (A.child i) a code x (f (Y y)) c
  let right (x y : V) (c : Fin k) := Hit (A.child l) b code y (g (X x)) c
  have pick (x y : V) : ∃ c, left x y c ∨ right x y c := by
    obtain ⟨t,ht|ht⟩ := h (X x) (Y y)
    · exact ⟨a t,.inl ⟨t,rfl,ht⟩⟩
    exact ⟨b t,.inr ⟨t,rfl,ht⟩⟩
  choose e he using pick
  have hl (x y c) (u : left x y c) : c ∈ A.active i \ A.active l := by
    obtain ⟨t,rfl,_⟩ := u
    exact ha t
  have hr (x y c) (u : right x y c) : c ∈ A.active l \ A.active i := by
    obtain ⟨t,rfl,_⟩ := u
    exact hb t
  have hp (x y c) (hc : e x y = c) : left x y c ∨ right x y c := hc ▸ he x y
  refine ⟨⟨e,fun x y => (he x y).imp (hl _ _ _) (hr _ _ _),?_,?_⟩⟩
  · intro c hc x z y hx hz
    have forced (w) (hw : e w y = c) : left w y c :=
      (hp w y c hw).resolve_right fun u => (mem_sdiff.mp (hr _ _ _ u)).2 hc
    exact Hit.equal (forced x hx) (forced z hz)
  intro c hc y z x hy hz
  have forced (w) (hw : e x w = c) : right x w c :=
    (hp x w c hw).resolve_left fun u => (mem_sdiff.mp (hl _ _ _ u)).2 hc
  exact Hit.equal (forced y hy) (forced z hz)

/-- The alphabet only has to fit the fine labels of the child stages. -/
theorem wiring (A : Blocks k q p B j D U V)
    (sep : ∀ i l, i ≠ l → s ≤ (A.active i \ A.active l).card)
    (cover : Cover M s) (fit : (j+1)*B ≤ M) : Nonempty (Glue A) := by
  have h : Fintype.card (Fin (j+1) × Fin B) ≤ Fintype.card (Fin M) := by simpa using fit
  obtain ⟨code⟩ := Embedding.nonempty_of_card_le h
  apply assemble
  intro i l hne
  let X := A.active i \ A.active l
  let Y := A.active l \ A.active i
  exact predict cover code (X.orderEmbOfCardLe (sep i l hne)).toEmbedding
    (Y.orderEmbOfCardLe (sep l i hne.symm)).toEmbedding
    (X.orderEmbOfCardLe_mem _) (Y.orderEmbOfCardLe_mem _)

end Ramsey.CliqueLift
