module
public import Ramsey.Expansion.BoardGoal

/-! # The minimum degree of a binary clique input -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.ExpansionEnd
open Palette Palette.Maximum Expansion BinaryRamsey

open MvPolynomial
variable {I F : Type} [Field F] {m D : ℕ}

theorem degree_bit (F : Type) [Field F] (z : I) (b : Bool) :
    (if b then (X z : MvPolynomial I F) else 1 - X z).totalDegree = 1 := by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte]
    have hu := totalDegree_sub (1 : MvPolynomial I F) (X z)
    have hv := totalDegree_sub (1 : MvPolynomial I F) (1-X z)
    rw [sub_sub_cancel,totalDegree_X,totalDegree_one] at hv
    rw [totalDegree_one,totalDegree_X] at hu
    omega
  exact totalDegree_X _

theorem indicator_degree (F : Type) [Field F] (i : I) (x : Vert m) :
    blockIndicator (F:=F) i x ≠ 0 ∧ (blockIndicator (F:=F) i x).totalDegree = m := by
  let f (b : Fin m) := if x b then (X (i,b) : MvPolynomial (I × Fin m) F) else 1-X (i,b)
  have aux (S : Finset (Fin m)) :
      ∏ b ∈ S, f b ≠ 0 ∧ (∏ b ∈ S, f b).totalDegree = S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert b S hb ih =>
      have hd : (f b).totalDegree = 1 := degree_bit _ _ _
      have hn : f b ≠ 0 := by
        intro e
        rw [e,totalDegree_zero] at hd
        contradiction
      rw [prod_insert hb,card_insert_of_notMem hb,totalDegree_mul_of_isDomain hn ih.1,hd,ih.2]
      exact ⟨mul_ne_zero hn ih.1,by omega⟩
  simpa only [card_univ,Fintype.card_fin,blockIndicator,f] using aux univ

theorem input_degree (F : Type) [Field F] (i j : I) (x y : Vert m) :
    (forbid (F:=F) i j x y).totalDegree = 2*m := by
  obtain ⟨hx,hx'⟩ := indicator_degree F i x
  obtain ⟨hy,hy'⟩ := indicator_degree F j y
  rw [forbid,totalDegree_mul_of_isDomain hx hy,hx',hy',two_mul]

/-- A proof below degree 2m would use only Boolean equations, all of
which vanish at the origin. -/
theorem baseline {g : RG m} (h : PC (cliqueInputs (Positions m) F g) D 1) : 2*m ≤ D := by
  by_contra! hd
  have he {p} (hp : PC (cliqueInputs (Positions m) F g) D p) :
      MvPolynomial.eval (fun _ => (0:F)) p = 0 := by
    induction hp with
    | input hi hc =>
      obtain ⟨i,j,_,x,y,_,rfl⟩ := hi
      rw [input_degree] at hc
      exact (hd.not_ge hc).elim
    | boolean z _ => simp
    | linear c d _ _ he₁ he₂ => simp only [MvPolynomial.smul_eq_C_mul,map_add,map_mul,he₁,he₂,mul_zero,add_zero]
    | times z _ _ _ => simp
  exact one_ne_zero ((map_one _).symm.trans (he h))

end Ramsey.ExpansionEnd
