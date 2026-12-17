module
public import Ramsey.Core.Exact

@[expose] public section

/-! # First violations with one distinguished variable

Give clauses omitting the selector priority. When clause i is violated,
an earlier clause j can be violated only if every selector literal of j
also belongs to i. For those j, all their selector literals are already
false. The remaining satisfaction tests therefore cost at most the
width after removing the selector.
-/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Core

open Parity (K Func Point IsProduct V one_V)
open StrictResPC (indicator indicator_one literal literal_degree)
open MvPolynomial (totalDegree_finsetProd)

variable {σ : Type} {n w : ℕ}

private theorem first_unique (q : Fin n → ℕ) (hq : Function.Injective q)
    (P : Fin n → Prop) (hp : ∃ i, P i) :
    ∃! i, P i ∧ ∀ j, q j < q i → ¬ P j := by
  let S := univ.filter P
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty] using hp
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image q hs
  have hi' := (mem_filter.mp hi).2
  refine ⟨i,⟨hi',fun j hj he => hj.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _,he⟩))⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  exact hq (le_antisymm (le_of_not_gt fun he => hj' i he hi')
    (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩)))

private theorem with_literals (hw : 1 ≤ w) (C : Finset (σ × Bool))
    (J : Finset (Fin n)) (Q : Fin n → Func σ) (hQ : ∀ j, Q j ∈ V σ w) :
    IsProduct w (booleanEval (indicator K C) * ∏ j ∈ J, (1 - Q j)) := by
  let p := Sum.elim (fun l => booleanEval (literal K l)) (fun j => 1 - Q j)
  refine ⟨_,C.disjSum J,p,?_,?_⟩
  · rintro (l|j) _
    · exact booleanEval_mem_rm _ ((literal_degree K l).trans hw)
    · exact Submodule.sub_mem _ (one_V _ _) (hQ j)
  have he : booleanEval (indicator K C) = ∏ l ∈ C, booleanEval (literal K l) := by
    funext x
    rw [indicator, booleanEval, map_prod, prod_apply]
    rfl
  rw [prod_disjSum, he]
  rfl

/-- Each assignment belongs to exactly one initial support. The product
for that cell uses literal factors and tests of selector-free clauses. -/
theorem selector_partition [DecidableEq σ] (B : Fin n → Finset (σ × Bool)) (y : σ) (hw : 1 ≤ w)
    (hB : ∀ i, ((B i).filter fun l => l.1 ≠ y).card ≤ w)
    (hc : ∀ x : Point σ, ∃ i, ∀ l ∈ B i, x l.1 ≠ l.2) :
    ∃ D : Fin n → Func σ, (∀ i, IsProduct w (D i)) ∧
      (∀ i x, D i x ≠ 0 → ∀ l ∈ B i, x l.1 ≠ l.2) ∧ ∀ x, ∃! i, D i x ≠ 0 := by
  let C (i) := (B i).filter fun l => l.1 ≠ y
  let Q (i) := booleanEval (indicator K (C i))
  have hQ (i) : Q i ∈ V σ w := by
    apply booleanEval_mem_rm
    unfold indicator
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _l ∈ C i, 1 := sum_le_sum fun l _ => literal_degree K l
      _ ≤ w := by simpa [C] using hB i
  let has (i) := ∃ b, (y,b) ∈ B i
  let q (i : Fin n) := if has i then n+i.val else i.val
  have hq : Function.Injective q := by
    intro i j he
    unfold q at he
    split at he <;> split at he <;> omega
  let J (i) := univ.filter fun j => q j < q i ∧ ∀ b, (y,b) ∈ B j → (y,b) ∈ B i
  let D (i) := booleanEval (indicator K (B i)) * ∏ j ∈ J i, (1 - Q j)
  let bad (x : Point σ) (i) := ∀ l ∈ B i, x l.1 ≠ l.2
  have hd (i) (x : Point σ) : D i x ≠ 0 ↔ bad x i ∧ ∀ j, q j < q i → ¬bad x j := by
    have hn (L : Finset (σ × Bool)) :
        booleanEval (indicator K L) x ≠ 0 ↔ ∀ l ∈ L, x l.1 ≠ l.2 :=
      (show ∀ v : K, v ≠ 0 ↔ v = 1 by decide) _ |>.trans (indicator_one K L x)
    have he : ∀ v : K, 1 - v ≠ 0 ↔ ¬ v ≠ 0 := by decide
    simp only [D,Q, Pi.mul_apply, prod_apply, mul_ne_zero_iff, prod_ne_zero_iff,
      Pi.sub_apply, Pi.one_apply, he, hn]
    constructor
    · rintro ⟨hi,h⟩
      refine ⟨hi,fun j hj hj' => ?_⟩
      have hs (b) (hb : (y,b) ∈ B j) : (y,b) ∈ B i := by
        have hji : has j := ⟨b,hb⟩
        have hii : has i := by
          by_contra hh
          simp only [q,hji,hh,ite_true,ite_false] at hj
          omega
        obtain ⟨b',hb'⟩ := hii
        have eq : b = b' :=
          (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide)
            (x y) b b' (hj' _ hb) (hi _ hb')
        exact eq.symm ▸ hb'
      exact h j (mem_filter.mpr ⟨mem_univ _,hj,hs⟩) fun l hl => hj' l (mem_filter.mp hl).1
    rintro ⟨hi,h⟩
    refine ⟨hi,fun j hj hj' => h j (mem_filter.mp hj).2.1 ?_⟩
    rintro ⟨z,b⟩ hl
    by_cases hz : z = y
    · subst z
      exact hi _ ((mem_filter.mp hj).2.2 b hl)
    · exact hj' _ (mem_filter.mpr ⟨hl,hz⟩)
  refine ⟨D,fun i => with_literals hw (B i) (J i) Q hQ,
    fun i x hx => ((hd i x).mp hx).1,fun x => ?_⟩
  simp_rw [hd]
  exact first_unique q hq (bad x) (hc x)

end Ramsey.Core
