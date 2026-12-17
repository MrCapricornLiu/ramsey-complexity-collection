module
public import Ramsey.Strict
public import Ramsey.Local.Dag

@[expose] public section

/-! # Eliminating one part of a cover under a common condition

The conclusion C describes the condition by its falsifiers. Only on that
set must a packed test certify violation of an input. Each test contributes
one leaf and one inference, except that the final test can supply a leaf
directly when the tests cover all falsifiers of C.
-/

noncomputable section
open scoped Classical
namespace Ramsey

variable {σ I F : Type} [Field F] {a n k : ℕ} {P : I → MvPolynomial σ F}

/-- Strengthen every eligible line to a single original input. The unchanged
inferences remain sound and a semantically false root remains false. -/
theorem ResPC.strengthen (π : ResPC (Set.range P) a n)
    {C : I → Finset (MvPolynomial σ F)}
    (hd : ∀ i, ∀ q ∈ C i, q.totalDegree ≤ a)
    (hp : ∀ i x, booleanEval (P i) x = 1 → falsifies (C i) x) :
    Nonempty (StrictResPC C a n) := by
  let initial (i : Fin n) := ∃ j, ∀ x, falsifies (π.line i) x → falsifies (C j) x
  let line (i : Fin n) := if h : initial i then C h.choose else π.line i
  have stronger (i : Fin n) (x) : falsifies (π.line i) x → falsifies (line i) x := by
    unfold line
    split
    · rename_i h
      exact h.choose_spec x
    · exact id
  refine ⟨⟨line,?_,?_,?_⟩⟩
  · intro i
    unfold line
    split
    · exact hd _
    · exact π.bound i
  · intro i
    by_cases hi : initial i
    · exact .inl ⟨hi.choose, dite_eq_left hi⟩
    rcases π.rule i with ⟨_,⟨j,rfl⟩,h⟩ | ⟨j,k,hj,hk,h⟩
    · exact (hi ⟨j,fun x hx => hp j x (h x hx)⟩).elim
    · refine .inr ⟨j,k,hj,hk,fun x hx => ?_⟩
      rw [show line i = π.line i from dite_eq_right hi] at hx
      exact (h x hx).imp (stronger j x) (stronger k x)
  · obtain ⟨i,hi⟩ := π.root
    exact ⟨i, fun x => stronger i x (hi x)⟩

namespace Local.Prefix

variable {A : Set (MvPolynomial σ F)} {C : Line σ F}

/-- Reserve U for elimination after deriving a disjunction containing its
complement equations. The residual derivation costs k nodes. -/
theorem discharge (L : Prefix A a n) (P : I → MvPolynomial σ F) (U : Finset I)
    (hC : Bound a C) (he : ∀ i ∈ U, Encoded (P i) a)
    (hin : ∀ i ∈ U, ∃ p ∈ A, ∀ x, falsifies C x → booleanEval (P i) x = 1 →
      booleanEval p x = 1)
    (finish : ∀ D, Bound a D → (∀ x, falsifies D x → falsifies C x) →
      (∀ x, falsifies D x → ∀ i ∈ U, booleanEval (P i) x ≠ 1) → L.Append D k) :
    L.Append C (k + 2 * U.card) := by
  induction U using Finset.induction_on generalizing C with
  | empty =>
    rw [Finset.card_empty, mul_zero, add_zero]
    exact finish C hC (fun _ => id) (by simp)
  | insert i U hi ih =>
    obtain ⟨E,Q,hE,hQ,evE,evQ⟩ := he i (Finset.mem_insert_self _ _)
    obtain ⟨p,hp,hp'⟩ := hin i (Finset.mem_insert_self _ _)
    let D := insert Q C
    have hD : Bound a D := by
      unfold Bound D
      rw [Finset.forall_mem_insert]
      exact ⟨hQ,hC⟩
    have evD (x) : falsifies D x ↔ booleanEval (P i) x ≠ 1 ∧ falsifies C x := by
      unfold D falsifies
      rw [Finset.forall_mem_insert]
      simp only [ne_eq,evQ]
    have hpre : L.Append D (k + 2 * U.card) := by
      apply ih hD (fun j hj => he j (Finset.mem_insert_of_mem hj))
      · intro j hj
        obtain ⟨q,hq,h⟩ := hin j (Finset.mem_insert_of_mem hj)
        exact ⟨q,hq,fun x hx => h x ((evD x).mp hx).2⟩
      · intro B hB hBD hrest
        refine finish B hB (fun x hx => ((evD x).mp (hBD x hx)).2) ?_
        intro x hx j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ((evD x).mp (hBD x hx)).1
        · exact hrest x hx j hj
    obtain ⟨R,hR,hRD⟩ := hpre
    have hb : Bound a (C ∪ E) := by
      unfold Bound
      rw [Finset.forall_mem_union]
      exact ⟨hC,hE⟩
    have ev (x) : falsifies (C ∪ E) x ↔ falsifies C x ∧ booleanEval (P i) x = 1 := by
      rw [← evE]
      unfold falsifies
      rw [Finset.forall_mem_union]
    obtain ⟨S,hS,hSE⟩ := R.push hb (.inl ⟨p,hp,fun x hx =>
      hp' x ((ev x).mp hx).1 ((ev x).mp hx).2⟩)
    obtain ⟨T,hT,hTC⟩ := S.push hC (.inr ⟨_,_,hS D hRD,hSE,by
      intro x hx
      by_cases h : booleanEval (P i) x = 1
      · exact .inr ((ev x).mpr ⟨hx,h⟩)
      · exact .inl ((evD x).mpr ⟨h,hx⟩)⟩)
    unfold Append
    rw [Finset.card_insert_of_notMem hi,
      show n + (k + 2 * (U.card + 1)) = n + (k + 2 * U.card) + 1 + 1 by omega]
    exact ⟨T,(hR.trans hS).trans hT,hTC⟩

/-- A nonempty cover of the falsifiers of C can start with a consequence
of one of its inputs. The remaining tests cost two nodes each. -/
theorem guarded_cover (L : Prefix A a n) (P : I → MvPolynomial σ F) (U : Finset I)
    (hC : Bound a C) (hu : U.Nonempty) (he : ∀ i ∈ U, Encoded (P i) a)
    (hin : ∀ i ∈ U, ∃ p ∈ A, ∀ x, falsifies C x → booleanEval (P i) x = 1 →
      booleanEval p x = 1)
    (hc : ∀ x, falsifies C x → ∃ i ∈ U, booleanEval (P i) x = 1) :
    L.Append C (2 * U.card - 1) := by
  obtain ⟨i,hi⟩ := hu
  have hcount := Finset.card_erase_add_one hi
  rw [show 2 * U.card - 1 = 1 + 2 * (U.erase i).card by omega]
  apply L.discharge P (U.erase i) hC
    (fun j hj => he j (Finset.mem_of_mem_erase hj))
    (fun j hj => hin j (Finset.mem_of_mem_erase hj))
  intro D hD hsub hrest
  obtain ⟨p,hp,h⟩ := hin i hi
  refine L.push hD (.inl ⟨p,hp,fun x hx => h x (hsub x hx) ?_⟩)
  obtain ⟨j,hj,hx'⟩ := hc x (hsub x hx)
  by_cases heq : j = i
  · exact heq ▸ hx'
  · exact (hrest x hx j (Finset.mem_erase.mpr ⟨heq,hj⟩) hx').elim

end Local.Prefix
end Ramsey
