module
public import Ramsey.Slice.Layout

/-! # A diagonal tensor forced by an unsatisfiable family of tests -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset
namespace Ramsey.Slice
open Parity (K Func)

variable {I J X A D : Type} {m : ℕ} {g : RG m}
    {C : X → I → Bool} {E : Rel (J × X)} {p : J → A → X → K}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype D]

namespace Layout

variable (L : Layout g C E)

def features (c : D → Data m I J) (j : J) (v : D × I × Bool) : X → K :=
  L.entry (c v.1) j v.2.1 v.2.2

omit [Fintype J] [DecidableEq J] [Fintype D] in
theorem linear (c : D → Data m I J) (x : X) (i : D) (j : J) :
    L.piece (c i) x j ∈ words (L.features c j) 1 := by
  have e : L.piece (c i) x j = ∑ a, L.features c j (i,a,C x a) := by
    funext y
    rw [Finset.sum_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun _ _ => word _ _

omit [DecidableEq J] in
theorem identity (c : D → Data m I J) (hc : ∀ a, Legal g (c a))
    (hn : ∀ z, ∃ a, total (c a) z ≠ 0) (x : X) (y : J → X) :
    diag x univ y = mask E y * ∏ a, (1 + ∑ j, L.piece (c a) x j (y j)) := by
  by_cases hall : ∀ j, y j = x
  · obtain rfl := (funext hall : y = fun _ => x)
    have h (a j) := L.agree (hc a) x j
    simp [diag,mask,L.same,h]
  push Not at hall
  obtain ⟨j,hj⟩ := hall
  have hz : diag x univ y = 0 :=
    prod_eq_zero (mem_univ j) (Pi.single_eq_of_ne hj _)
  rw [hz]
  by_cases h : Accept E y
  · obtain ⟨w,hr,hb⟩ := L.witness x y h ⟨j,hj⟩
    obtain ⟨a,ha⟩ := hn (L.tuple x y w)
    rw [L.evaluate (hc _) _ _ h hr hb] at ha
    have he : 1 + ∑ j, L.piece (c a) x j (y j) = 0 :=
      (show ∀ u : K, u ≠ 0 → 1+u=0 by decide) _ ha
    rw [prod_eq_zero (mem_univ a) he,mul_zero]
  simp [mask,h]

end Layout

variable [Fintype A] [Fintype X] {r : ℕ}

theorem obstruction (L : Layout g C E) (he : ∀ ⦃u v⦄, E u v → E v u)
    (hp : LinearLinks E p) (e : Slots I J ≃ Positions m)
    {T : Finset (Func (Variable m))}
    (ht : Critical.Tests T (Submodule.span K (Core.inputs (Core.signed g))))
    (hd : T.card < Fintype.card J * (r+1)) :
    Fintype.card X ≤ Fintype.card J *
      ((sets A (Fintype.card J)).card * (sets (↥T × I × Bool) r).card) := by
  obtain ⟨c,hc,hn⟩ := certify e ht
  refine bound (q:=L.features c) (D:=↥T) (by simpa using hd) (mask_low he hp) ?_
  exact fun x => ⟨_,L.linear c x,L.identity c hc hn x⟩

end Ramsey.Slice
