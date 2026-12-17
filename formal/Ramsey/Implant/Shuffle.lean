module
public import Ramsey.Implant.Patterns

/-! # Exchange independent marks with the edges incident to the anchors -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {ι X F : Type} [DecidableEq ι] [Field F] {J : Finset ι} {z : X}
  {U : Submodule F (X → F)} {r : ℕ}


abbrev Pair (J : Finset ι) (X : Type) := BitsGraph (ι × X) × Mask ι X (Pattern J)

def trade (z : X) (p : Pair J X) : Pair J X :=
  (fun u v => if ordinary J z u.1 u.2 then
    if h : v.1 ∈ J ∧ v.2 = z then xor (p.1 v u) (p.2 u.1 u.2 ⟨v.1,h.1⟩)
      else p.1 u v
    else p.1 u v,
   fun i x => if ordinary J z i x then colors p.1 J z i x else p.2 i x)

theorem original (p : Pair J X) {u : ι × X} (h : ¬ordinary J z u.1 u.2) (v) :
    (trade z p).1 u v = p.1 u v := by simp [trade,h]

theorem reads (p : Pair J X) {i : ι} {x : X} (h : ordinary J z i x) :
    colors (trade z p).1 J z i x = p.2 i x := by
  funext j
  have hh : ¬ ordinary J z j z := fun hn => hn ⟨j.2,rfl⟩
  have hx (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl
  simp [colors,edge,trade,h,hh,j.2,hx]

theorem involution (z : X) : Involutive (trade (J:=J) z) := by
  intro p
  apply Prod.ext
  · funext ⟨i,x⟩ ⟨j,y⟩
    by_cases ho : ordinary J z i x
    · by_cases ht : j ∈ J ∧ y = z
      · obtain ⟨hj,rfl⟩ := ht
        have hn : ¬ordinary J y j y := fun h => h ⟨hj,rfl⟩
        simp [trade,ho,hj,hn,colors,edge]
      · simp [trade,ho,ht]
    · simp [trade,ho]
  · funext i x
    change (if ordinary J z i x then colors (trade z p).1 J z i x
      else (trade z p).2 i x) = _
    by_cases h : ordinary J z i x
    · exact (ite_eq_left h).trans (reads p h)
    simp [trade,h]

theorem ordinary_same (z : X) (p : Pair J X) : same p.1 (trade z p).1 J z := by
  intro i x j y hx hy
  unfold edge
  have hx' : ¬(i ∈ J ∧ x = z) := hx
  have hy' : ¬(j ∈ J ∧ y = z) := hy
  simp [trade,hx,hy,hx',hy']

theorem ready_swap (z : X) (p : Pair J X) :
    ready U (trade z p).1 z (colors (trade z p).1 J z) r ↔ ready U p.1 z p.2 r := by
  have he (q w) : chosen z (colors (trade z p).1 J z) q w = chosen z p.2 q w := by
    funext i x
    by_cases h : ordinary J z i x
    · simp [chosen,h,reads p h]
    · simp [chosen,h]
  have ha : ready U (trade z p).1 z (colors (trade z p).1 J z) r ↔
      ready U (trade z p).1 z p.2 r := by simp only [ready,he]
  exact ha.trans ⟨ready_of_same (fun _ _ _ _ hx hy => (ordinary_same z p _ _ _ _ hx hy).symm),
    ready_of_same (ordinary_same z p)⟩

variable {b : ℕ} [Fintype ι]

def uniform (g : BitsGraph (ι × Vert b)) (z : Vert b) (M : Mask ι (Vert b) (Pattern J)) : Prop :=
  ∀ (F : Type) [Field F], ready (rm F (b/32)) g z M (b/8)

theorem exchange (J : Finset ι) (z : Vert b) :
    (𝔼 g, flag (¬ uniform g z (colors g J z))) =
      𝔼 g, 𝔼 M : Mask ι (Vert b) (Pattern J), flag (¬uniform g z M) := by
  let A := fun p : Pair J (Vert b) => flag (¬uniform p.1 z (colors p.1 J z))
  let B := fun p : Pair J (Vert b) => flag (¬uniform p.1 z p.2)
  have he : (𝔼 p, B p) = 𝔼 p, A p := by
    apply Fintype.expect_bijective (trade z) (involution z).bijective
    intro p
    simp only [A,B,uniform,ready_swap]
  simp only [A,B,← univ_product_univ,expect_product,Fintype.expect_const] at he
  exact he.symm

end Ramsey.Implant
