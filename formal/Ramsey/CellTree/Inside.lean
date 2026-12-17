module
public import Ramsey.CellTree.Labels
public import Ramsey.CellTree.Refine

/-! # Identifying an actual violated input in a product of cells -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellTree

open BinaryRamsey Local Tree Search Parity MvPolynomial

variable {m d v : ℕ} {g : RG m} {Z : Type} {c : Vert m → Z} {S : Set (Assignment m)}

def slot (i : Position m) (b : Fin m) : Variable m := some (i,b)
def atName (i : Position m) (x : Assignment m) : Vert m := x ∘ slot i
def tags (c : Vert m → Z) (x : Assignment m) (i : Position m) : Z := c (atName i x)

theorem tags_sep (h : Separates c d) : Separates (tags c) d := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  obtain ⟨f,hf,hf',P,hP,he⟩ := h _ _ hi
  refine ⟨fun z => f (z i),hf,hf',rename (slot i) P,
    (totalDegree_rename_le _ _).trans hP,fun z => ?_⟩
  exact (show booleanEval (rename (slot i) P) z = booleanEval P (z ∘ slot i) by
    simp [booleanEval,eval_rename,Function.comp_def]) ▸ he (z ∘ slot i)

def hit (g : RG m) (z : ClauseIndex m) (x : Assignment m) : Prop :=
  atName z.1.1.1 x = z.2.1 ∧ atName z.1.1.2 x = z.2.2 ∧
    (z.2.1 = z.2.2 ∨ edge g z.2.1 z.2.2 ≠ x none)

theorem hit_exists (hu : Unsat (simple g)) (x : Assignment m) :
    ∃ z, hit g z x := by
  have hv : ∃ C, IsInput (simple g) C ∧ ¬Sat x C := by
    by_contra! h'
    exact hu ⟨x,h'⟩
  obtain ⟨_,⟨i,j,hij,u,w,rfl⟩,hc⟩ := hv
  exact ⟨(⟨(i,j),hij⟩,u,w),(sat_clause g x i j u w).mp hc⟩

lemma inside (hu : Unsat (simple g)) (hc : Interpolates v c) (hd : v+v ≤ d)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x none = y none ∧ tags c x = tags c y) :
    Tree (axioms g) d S (Fintype.card (ClauseIndex m)) := by
  rw [← Finset.card_univ]
  apply scan_inputs (hit g)
  · intro x _
    obtain ⟨z,hz⟩ := hit_exists hu x
    exact ⟨z,mem_univ _,hz⟩
  · rintro ⟨⟨⟨i,j⟩,hij⟩,u,w⟩ _ x hx ⟨hu,hw,hx'⟩
    change atName i x = u at hu
    change atName j x = w at hw
    change u = w ∨ edge g u w ≠ x none at hx'
    obtain ⟨f,hf,he⟩ := hc u
    obtain ⟨h,hh,he'⟩ := hc w
    obtain ⟨Q,hQ,eq⟩ := V_rep (mul_V (pull (slot i) hf) (pull (slot j) hh))
    refine ⟨_,hQ.trans hd,fun y hy => ?_⟩
    obtain ⟨hy',htag⟩ := hs y hy x hx
    have hu' : c (atName i y) = c u := hu ▸ congrFun htag i
    have hw' : c (atName j y) = c w := hw ▸ congrFun htag j
    change booleanEval Q y ≠ 0 ↔ atName i y = u ∧ atName j y = w ∧
      (u = w ∨ edge g u w ≠ y none)
    rw [eq,Pi.mul_apply,he (y ∘ slot i) hu',he' (y ∘ slot j) hw',hy']
    simp [hx',atName,and_comm]
  · rintro ⟨⟨⟨i,j⟩,hij⟩,u,w⟩ _
    refine ⟨ramseyInput g i j u w,⟨_,_,hij.ne,_,_,rfl⟩,fun y _ hy => ?_⟩
    rw [booleanEval_ramseyInput,ite_eq_left]
    exact hy

end Ramsey.CellTree
