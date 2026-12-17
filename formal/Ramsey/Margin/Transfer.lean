module
public import Ramsey.Margin.Refund
public import Ramsey.Margin.Retain

/-! # Survival of the retained patterns under every prescribed edit -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
set_option synthInstance.maxSize 1024
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g h : RG m} {A : Finset (Vert b)}


theorem plain {j : Positions m} {x : Vert b} (hp : Injective (uncurry P))
    (hx : ordinary J z j x) : ¬ ∃ l ∈ J, P l z = P j x := by
  rintro ⟨l,hl,he⟩
  obtain ⟨rfl,rfl⟩ := (labels_eq hp).mp he
  exact hx ⟨hl,rfl⟩

theorem ordinary_edges (hp : Injective (uncurry P)) :
    same (induced P (restored P i J z g h A)) (induced P h) J z := by
  intro j x l y hx hy
  have hn : ¬ reserve P i J z g A (P j x) (P l y) := by
    rintro (⟨h',_⟩|⟨h',_⟩)
    · exact plain hp hx h'
    exact plain hp hy h'
  exact (restored_edge _ _).trans (ite_eq_right hn)

theorem lose (hp : Injective (uncurry P)) (hh : requested P i J z h A)
    {j l : Positions m} {x : Vert b} (hx : ordinary J z j x) (hl : l ∈ J)
    (h₁ : edge (restored P i J z g h A) (P l z) (P j x) = true)
    (h₂ : edge h (P l z) (P j x) ≠ true) :
    j = i ∧ common P i J z (restored P i J z g h A) x := by
  rw [restored_edge] at h₁
  split at h₁
  · rename_i hr
    rcases hr with ⟨_,hd⟩|⟨ht,_⟩
    · rcases hd with ht|⟨u,he,hu⟩
      · exact (plain hp hx ht).elim
      obtain ⟨rfl,rfl⟩ := (labels_eq hp).mp he
      refine ⟨rfl,?_⟩
      rcases hu with ha|ha
      · exact (h₂ ((hh.2 _).mpr ha _ hl)).elim
      intro v hv
      rw [restored_edge,ite_eq_left (show reserve P _ _ _ g A _ _ from
        .inl ⟨⟨v,hv,rfl⟩,.inr ⟨u,rfl,.inr ha⟩⟩)]
      exact ha v hv
    exact (plain hp hx ht).elim
  contradiction

theorem link (hp : Injective (uncurry P)) (hh : requested P i J z h A)
    (V : Finset (Positions m)) (hv : V ⊆ J) (j : Positions m) (x : Vert b)
    (hx : ordinary J z j x) (he : V ≠ J ∨ j ≠ i)
    (hc : accepts (code J V) (colors (induced P (restored P i J z g h A)) J z j x)) :
    links (induced P h) V z j x := by
  intro l hl
  have ha := hc.1 ⟨l,hv hl⟩ (by simpa [code])
  by_contra hbad
  obtain ⟨rfl,hc'⟩ := lose hp hh hx (hv hl) ha hbad
  have ht := hc.2 (funext (fun u => hc' _ u.property))
  apply he.resolve_right (not_not.mpr rfl)
  refine Subset.antisymm hv (fun u hu => ?_)
  simpa [code] using (show code J V ⟨u,hu⟩ = true from congrFun ht ⟨u,hu⟩)

end Ramsey.Margin
