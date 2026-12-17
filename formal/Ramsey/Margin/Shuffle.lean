module
public import Ramsey.Implant.Force
public import Ramsey.Margin.Retain

/-! # Independent marks with a variable number of required neighbours -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin
open Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {ι X F : Type} [DecidableEq ι] [Field F] {J : Finset ι} {z : X}
  {U : Submodule F (X → F)}


theorem ready_swap (z : X) (p : Pair J X) :
    ready U (trade z p).1 z (colors (trade z p).1 J z) ↔ ready U p.1 z p.2 := by
  have he (q w) : chosen z (colors (trade z p).1 J z) q w = chosen z p.2 q w := by
    funext i x
    by_cases h : ordinary J z i x
    · simp [chosen,h,reads p h]
    · simp [chosen,h]
  have ha : ready U (trade z p).1 z (colors (trade z p).1 J z) ↔
      ready U (trade z p).1 z p.2 := by simp only [ready,he]
  exact ha.trans ⟨ready_of_same (fun _ _ _ _ hx hy => (ordinary_same z p _ _ _ _ hx hy).symm),
    ready_of_same (ordinary_same z p)⟩

variable {b : ℕ} [Fintype ι]

def uniform (g : BitsGraph (ι × Vert b)) (z : Vert b) (M : Mask ι (Vert b) (Pattern J)) : Prop :=
  ∀ (F : Type) [Field F], ready (rm F (b/32)) g z M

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

def monochrome (q : Pattern J) (M : Mask ι X (Pattern J)) (i : ι) (x : X) :=
  accepts q (M i x)

omit [DecidableEq ι] [Fintype ι] in
theorem force (hj : J.Nonempty) (p : Pair J X) (z : X) (q : Pattern J) (w : ι → Option X) :
    ∃ d : Adjust J, chosen z p.2 q w = monochrome q (shift (change z w d) p).2 := by
  obtain ⟨q',hne⟩ := other hj q
  let d : Adjust J := fun i => (fun j => xor (p.2 i z j) (q' j),
    fun j => xor (p.2 i ((w i).getD z) j) (q j))
  refine ⟨d,?_⟩
  funext i x
  have he : (shift (change z w d) p).2 i x =
      if ¬ordinary J z i x then q' else if w i = some x then q else p.2 i x := by
    funext j
    change xor (p.2 i x j) (change z w d i x j) = _
    by_cases ho : ordinary J z i x
    · by_cases hw : w i = some x <;> simp [change,d,ho,hw]
    · have hx : x = z := (not_not.mp ho).2
      subst x
      simp [change,d,ho]
  by_cases ho : ordinary J z i x
  · by_cases hw : w i = some x <;> simp [monochrome,chosen,he,ho,hw,self]
  · simp [monochrome,chosen,he,ho,hne]


def misses (q : Pattern J) (p : Pair J (Vert b)) : Prop :=
  ¬ ∀ (F : Type) [Field F], ∀ S : Finset ι, S.card ≤ (holes q).card+1 →
    Regular (rm F (b/32)) (active (graph p.1) (monochrome q p.2)) S

theorem witness (hj : J.Nonempty) (p : Pair J (Vert b)) (z : Vert b)
    (hf : ¬uniform p.1 z p.2) :
    ∃ u : Options J (Vert b), misses u.1 (shift (change z u.2.1 u.2.2) p) := by
  by_contra h
  apply hf
  intro F _ q w S hs
  obtain ⟨d,hd⟩ := force hj p z q w
  have hr : ¬misses q (shift (change z w d) p) := fun hx => h ⟨(q,w,d),hx⟩
  rw [hd]
  exact (not_not.mp hr) F S hs

end Ramsey.Margin
