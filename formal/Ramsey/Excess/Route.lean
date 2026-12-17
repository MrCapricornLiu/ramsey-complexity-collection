module
public import Ramsey.Excess.Display
public import Ramsey.Slice.Potential

/-! # From global pair tests to signed cross tables -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open BinaryRamsey Ramsey.Signed
open Ramsey.Slice (Coeff Legal total)
open Ramsey.Parity (K Func)
namespace Ramsey.Excess

variable {m r n d : ℕ} {Z : Type} [Fintype Z] {G : SimpleGraph (Vertex r n)} {g : RG m}

abbrev Seats (r : ℕ) (Z : Type) := Fin r ⊕ Fin r ⊕ Z
abbrev Data (m r : ℕ) (Z : Type) := Coeff (Seats r Z) (Vert m)

def val (c : Data m r Z) (i j : Fin r) (x y : Vert m) : K :=
  c (.inl i) (.inr (.inl j)) x y + c (.inr (.inl j)) (.inl i) y x

lemma total_eq (c : Data m r Z) (hc : Legal g c)
    (x y : Fin r → Vert m) (f : Z → Vert m)
    (hx : ∀ i j, i ≠ j → (simple g).Adj (x i) (x j))
    (hy : ∀ i j, i ≠ j → (simple g).Adj (y i) (y j))
    (hf : ∀ i j, i ≠ j → (simple g).Adj (f i) (f j))
    (hL : ∀ i j, (simple g).Adj (x i) (f j))
    (hR : ∀ i j, (simple g).Adj (y i) (f j)) :
    total c (Sum.elim x (Sum.elim y f)) = ∑ i, ∑ j, val c i j (x i) (y j) := by
  have same {I : Type} (e : I → Seats r Z) (u : I → Vert m)
      (h : ∀ i j, i ≠ j → (simple g).Adj (u i) (u j)) (i j : I) :
      c (e i) (e j) (u i) (u j) = 0 := by
    apply hc
    by_cases hn : i = j
    · exact .inl (congrArg e hn)
    exact .inr ((simple_adj _ _ _).mp (h i j hn))
  have cross (i j) (x y) (h : (simple g).Adj x y) : c i j x y = 0 :=
    hc _ _ _ _ (.inr ((simple_adj _ _ _).mp h))
  have l i j := cross (.inl i) (.inr (.inr j)) _ _ (hL i j)
  have r i j := cross (.inr (.inl i)) (.inr (.inr j)) _ _ (hR i j)
  have l' i j := cross (.inr (.inr j)) (.inl i) _ _ (hL i j).symm
  have r' i j := cross (.inr (.inr j)) (.inr (.inl i)) _ _ (hR i j).symm
  simp only [total,Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    same Sum.inl x hx,same (fun i => Sum.inr (Sum.inl i)) y hy,
    same (fun i => Sum.inr (Sum.inr i)) f hf,l,r,l',r',sum_const_zero,zero_add,add_zero]
  simp only [val,sum_add_distrib]
  congr 1
  rw [sum_comm]

lemma transfer (D : Display G (simple g) Z)
    (c : Fin d → Data m r Z) (hc : ∀ i, Legal g (c i))
    (ht : ∀ x, ∃ i, total (c i) x ≠ 0) :
    ∃ T : Tables r n d, Signed.Tests G d T := by
  let T : Tables r n d := fun i j x y l =>
    val (c l) i j (D.send (left i x)) (D.send (right j y))
  refine ⟨T,?_,?_⟩
  · intro i j x y h
    funext z
    have he := D.good _ _ h
    change val _ _ _ _ _ = 0
    rw [val,hc _ _ _ _ _ (.inr ((simple_adj _ _ _).mp he)),
      hc _ _ _ _ _ (.inr ((simple_adj _ _ _).mp he.symm)),add_zero]
  intro X Y hX hY hm he
  obtain ⟨f,hf,hL,hR⟩ := D.fill X Y hm
  let x i := D.send (left i (X i))
  let y i := D.send (right i (Y i))
  obtain ⟨j,hj⟩ := ht (Sum.elim x (Sum.elim y f))
  apply hj
  rw [total_eq _ (hc _) x y f (fun i j h => D.good _ _ (hX i j h))
    (fun i j h => D.good _ _ (hY i j h)) hf hL hR]
  have he' := congrFun he j
  simp only [Finset.sum_apply, Pi.zero_apply] at he'
  exact he'

lemma required (hG : Hard G)
    (D : Display G (simple g) Z) (hm : 2*r + Fintype.card Z = 3*m)
    {T : Finset (Func (Variable m))}
    (ht : Critical.Tests T (Submodule.span K (Core.inputs (Core.signed g)))) :
    r*r ≤ 4*T.card := by
  have eq : Fintype.card (Seats r Z) = Fintype.card (Positions m) := by
    simp only [Seats,Positions,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨c,hc,h⟩ := Slice.certify (g:=g) (Fintype.equivOfCardEq eq) ht
  let e : T ≃ Fin T.card := T.equivFin
  obtain ⟨U,hU⟩ := transfer D (c ∘ e.symm) (fun i => hc _) (by
    intro x
    obtain ⟨i,hi⟩ := h x
    exact ⟨e i, by simpa using hi⟩)
  exact hG _ _ hU

end Ramsey.Excess
