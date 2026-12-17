module
public import Ramsey.Implant.Patterns

/-! # Complete the designated clique and prescribe its common neighbourhood -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

variable {ι X F : Type} [LinearOrder ι] [Field F]
  {g : BitsGraph (ι × X)} {J V : Finset ι} {i a : ι} {z : X}
  {U : Submodule F (X → F)} (A : Set X)


/-- For each unwanted common neighbour, just switch off the edge to a. -/
def want (g : BitsGraph (ι × X)) (i a : ι) (J : Finset ι) (z : X) (j : ι) (x : X) : Bool :=
  if x ∈ A then true else
    if links g J z i x ∧ j = a then false else edge g (j,z) (i,x)

def edit (g : BitsGraph (ι × X)) (i a : ι) (J : Finset ι) (z : X) :
    BitsGraph (ι × X) := fun u v =>
  if ordinary J z u.1 u.2 then g u v else
    if ordinary J z v.1 v.2 then
      if v.1 = i then xor (want A g i a J z u.1 v.2) (g v u) else g u v
    else decide (u.1 < v.1)

theorem edit_same (g : BitsGraph (ι × X)) (i a : ι) (J : Finset ι) (z : X) :
    same g (edit A g i a J z) J z := by
  intro j x l y hx hy
  simp [edge,edit,hx,hy]

theorem edit_complete (g : BitsGraph (ι × X)) (i a : ι) (J : Finset ι) (z : X) :
    complete (edit A g i a J z) J z := by
  intro j hj l hl hne
  rcases lt_or_gt_of_ne hne with h|h <;>
    simp [edge,edit,ordinary,hj,hl,h,not_lt_of_ge h.le]

theorem edit_pair (g : BitsGraph (ι × X)) (hi : i ∉ J) (a : ι) {j : ι} (hj : j ∈ J)
    (z x : X) :
    edge (edit A g i a J z) (j,z) (i,x) = want A g i a J z j x := by
  simp [edge,edit,ordinary,hj,hi]

theorem edit_link (g : BitsGraph (ι × X)) (hi : i ∉ J) (ha : a ∈ J)
    (z x : X) : links (edit A g i a J z) J z i x ↔ x ∈ A := by
  constructor
  · intro he
    by_contra hn
    have hall : links g J z i x := by
      intro j hj
      have h := he j hj
      rw [edit_pair _ g hi a hj, want,ite_eq_right hn] at h
      split at h
      · contradiction
      exact h
    have h := he a ha
    rw [edit_pair _ g hi a ha] at h
    simp [want,hn,hall] at h
  · intro hx j hj
    rw [edit_pair _ g hi a hj]
    simp [want,hx]

theorem pattern_ok (g : BitsGraph (ι × X)) (hi : i ∉ J) (a : ι)
    (z : X) (V : Finset ι) (hv : V ⊆ J) (j : ι) (x : X)
    (ho : ordinary J z j x) (h : V ≠ J ∨ j ≠ i)
    (hc : colors g J z j x = code J V) :
    links (edit A g i a J z) V z j x := by
  have he (l : ι) (hl : l ∈ J) : edge g (l,z) (j,x) = true ↔ l ∈ V := by
    have hw := congrFun hc ⟨l,hl⟩
    simpa only [colors,code,hw,decide_eq_true_eq] using
      (show colors g J z j x ⟨l,hl⟩ = true ↔ l ∈ V by rw [hw]; simp [code])
  intro l hl
  have hy := hv hl
  have hold := (he l hy).mpr hl
  by_cases hji : j = i
  · subst j
    have hx : ¬links g J z i x := fun h' =>
      (h.resolve_right (not_not.mpr rfl)) (Subset.antisymm hv (fun u hu => (he _ hu).mp (h' _ hu)))
    rw [edit_pair A g hi a hy]
    simp [want,hx,hold]
  simpa [edge,edit,ho,hji] using hold

theorem instantiated [Fintype X] (hi : i ∉ J) (ha : a ∈ J)
    (hg : ready U g z (colors g J z) (J.card+1)) :
    Through U (edit A g i a J z) (J.card+1) ↔ Spectrum.Determines U A :=
  exact_test (edit_same _ _ _ _ _ _) hg hi (edit_complete _ _ _ _ _ _) (edit_link _ _ hi ha _)
    (pattern_ok _ _ hi _ _)

end Ramsey.Implant
