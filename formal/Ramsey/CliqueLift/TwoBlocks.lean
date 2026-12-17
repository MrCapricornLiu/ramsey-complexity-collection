module
public import Ramsey.CliqueLift.Inside

/-! # Bounding the active and passive parts of a clique -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueLift

namespace Glue

variable {V : Type} {k q p B j D : ℕ} {U : Finset (Fin k)}
    {A : Blocks k q p B j D U V} (G : Glue A) {c : Fin k}
    {S : Finset (Fin D × V)} {y : Fin D × V}

/-- A fixed passive neighbour pins the old fine label throughout
the active side. Hence the new fine label is constant there too. -/
theorem active_bound (h : Mono G.edge c S) (hy : y ∈ S) (hp : c ∉ A.active y.1) :
    (S.filter fun x => c ∈ A.active x.1).card ≤ p := by
  let T := S.filter fun x => c ∈ A.active x.1
  have sub : T ⊆ S := filter_subset _ _
  have act (x) (hx : x ∈ T) : c ∈ A.active x.1 := (mem_filter.mp hx).2
  have diff (x) (hx : x ∈ T) : x.1 ≠ y.1 := by
    intro e
    exact hp (e ▸ act x hx)
  have edge (x) (hx : x ∈ T) : G.edge x y = c :=
    h x (sub hx) y hy (fun e => diff x hx (congrArg Prod.fst e))
  change T.card ≤ p
  rcases T.eq_empty_or_nonempty with h₀|⟨z,hz⟩
  · simp [h₀]
  apply G.fine c T (h.subset sub) (A.label c z)
  intro x hx
  have hxz := G.same_block h (sub hx) (sub hz) (iff_of_true (act x hx) (act z hz))
  apply A.promote (act x hx) (act z hz)
  exact G.pin c x z y (act x hx) hxz (diff x hx) (edge x hx) (edge z hz)

theorem cap : Capped G.edge (q+p) := by
  intro c S h
  by_cases ha : ∀ x ∈ S, c ∈ A.active x.1
  · refine G.inside_bound h (fun x hx y hy => iff_of_true (ha x hx) (ha y hy)) ?_
    exact fun i T ht _ => (A.child i).cap c T ht
  push Not at ha
  obtain ⟨y,hy,hp⟩ := ha
  have hq : (S.filter fun x => c ∉ A.active x.1).card ≤ q := by
    apply G.coarse c _ (h.subset (filter_subset _ _)) 0
    intro x hx
    simp [Blocks.tag,(mem_filter.mp hx).2]
  have ht := G.active_bound h hy hp
  have hs := card_filter_add_card_filter_not (s:=S) (fun x => c ∈ A.active x.1)
  omega

def stage : Stage k q p B (j+1) U (Fin D × V) where
  edge := G.edge
  tag := A.tag
  old := A.old
  symm := G.symm
  cap := G.cap
  coarse := G.coarse
  fine := G.fine
  outside := A.outside

end Glue

end Ramsey.CliqueLift
