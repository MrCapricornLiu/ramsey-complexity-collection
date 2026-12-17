module
public import Ramsey.CellTerminal.Scan
public import Ramsey.CellLens.Interpolation

/-! # Low-degree indicators on one or two interpolation cells -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellTerminal
open BinaryRamsey Local Local.Search CellTree CellDag CellLens
open Parity (K V Func V_mono mul_V one_V)

variable {m d e : ℕ} {S : Set (Assignment m)} {A B : Finset (Vert m)}

theorem unary_test (i : Position m) (p : Vert m → Prop) (hd : d ≤ degree m)
    (hA : Interp d A) (ha : ∀ x ∈ S, atName i x ∈ A) :
    Testable S (fun x => p (atName i x)) := by
  obtain ⟨f,hf,he⟩ := extend_on hA p
  exact ⟨_,V_mono _ hd (CellTree.pull (slot i) hf),fun x hx => he _ (ha _ hx)⟩

/-- A bivariate indicator is a sum of products of univariate indicators.
Exactly one summand can contribute at any point of the cell. -/
theorem product_test (i j : Position m) (p : Vert m → Vert m → Prop)
    (hd : d + e ≤ degree m) (hA : Interp d A) (hB : Interp e B)
    (ha : ∀ x ∈ S, atName i x ∈ A) (hb : ∀ x ∈ S, atName j x ∈ B) :
    Testable S (fun x => p (atName i x) (atName j x)) := by
  choose f hf he using fun a : A => hA a.val a.property
  choose q hq hq' using fun a : A => extend_on hB (p a.val)
  let t : A → Func (Variable m) :=
    fun a x => f a (atName i x) * q a (atName j x)
  have ht (a : A) : t a ∈ V (Variable m) (degree m) :=
    V_mono _ hd (mul_V (CellTree.pull (slot i) (hf a)) (CellTree.pull (slot j) (hq a)))
  refine ⟨∑ a, t a,Submodule.sum_mem _ fun a _ => ht a,?_⟩
  intro x hx
  let z : A := ⟨atName i x,ha x hx⟩
  rw [Finset.sum_apply,Fintype.sum_eq_single z]
  · simp [t,z,he _ _ (ha x hx),hq' _ _ (hb x hx)]
  · intro a hn
    have hne : atName i x ≠ a.val := fun h => hn (Subtype.ext h.symm)
    simp [t,he _ _ (ha x hx),hne]

theorem Testable.congr {P Q : Assignment m → Prop} (h : Testable S P)
    (he : ∀ x ∈ S, P x ↔ Q x) : Testable S Q := by
  obtain ⟨f,hf,ht⟩ := h
  refine ⟨f,hf,fun x hx => ?_⟩
  rw [ht _ hx,he _ hx]

abbrev Entry (m : ℕ) := Pairs m × Fin 3
abbrev Table (m : ℕ) := Pairs m → Fin 3 → Local.Point m → Bool → Prop

def applies (H : Table m) (k : Entry m) (x : Assignment m) :=
  H k.1 k.2 (readPair k.1 x) (x none)

def touches (T : Finset (Position m)) (k : Entry m) :=
  k.1.val.1 ∈ T ∨ k.1.val.2 ∈ T

theorem pair_eval (i : Pairs m) (x : Assignment m) :
    readPair i x = Sum.elim (atName i.val.1 x) (atName i.val.2 x) := by
  funext z
  cases z <;> rfl

theorem pair_test (H : Table m) (k : Entry m) (c : Bool)
    (hc : ∀ x ∈ S, x none = c)
    (hA : Interp (CellDag.half m) A) (hB : Interp (CellDag.half m) B)
    (ha : ∀ x ∈ S, atName k.1.val.1 x ∈ A) (hb : ∀ x ∈ S, atName k.1.val.2 x ∈ B) :
    Testable S (applies H k) := by
  have hd : CellDag.half m + CellDag.half m ≤ degree m := by unfold CellDag.half; omega
  refine (product_test _ _ (fun u v => H k.1 k.2 (Sum.elim u v) c) hd hA hB ha hb).congr ?_
  intro x hx
  rw [applies,pair_eval,hc x hx]

/-- In every entry touching T at least one name is already fixed.
The test on the other name uses the larger degree bound. -/
theorem star_test (H : Table m) (k : Entry m) {c : Bool} {T : Finset (Position m)}
    {v : Position m → Vert m} {I : Position m → Finset (Vert m)}
    (hc : S ⊆ centre c T v) (hi : ∀ i, Interp (degree m - 1) (I i))
    (hs : ∀ x ∈ S, ∀ i, atName i x ∈ I i) (hk : touches T k) :
    Testable S (applies H k) := by
  have hd : degree m - 1 ≤ degree m := Nat.sub_le _ _
  rcases hk with ha | hb
  · let p := fun b => H k.1 k.2 (Sum.elim (v k.1.val.1) b) c
    refine (unary_test k.1.val.2 p hd (hi _) fun x hx => hs x hx _).congr ?_
    intro x hx
    rw [applies,pair_eval,(hc hx).1,(hc hx).2 _ ha]
  · let p := fun a => H k.1 k.2 (Sum.elim a (v k.1.val.2)) c
    refine (unary_test k.1.val.1 p hd (hi _) fun x hx => hs x hx _).congr ?_
    intro x hx
    rw [applies,pair_eval,(hc hx).1,(hc hx).2 _ hb]

end Ramsey.CellTerminal
