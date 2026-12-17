module
public import Ramsey.Local.Dag
public import Ramsey.Strict
public import Ramsey.Bridge

@[expose] public section

/-! # A size upper bound for every field and every positive equation degree

At any node with free bits U, the disjunction is false on a subcube
determined by the other bits. At a leaf it is implied by a single input.
Every internal node merges two subcubes and costs one inference.
-/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey

open Local (Prefix Bound Line)
open StrictResPC (literal literal_degree literal_eval)

variable {σ F : Type} [Field F] {A : Set (MvPolynomial σ F)} {d n : ℕ}

private theorem split_all (hd : 1 ≤ d)
    (cover : ∀ x, ∃ p ∈ A, booleanEval p x = 1) (U : Finset σ)
    (L : Prefix A d n) (C : Line σ F) (hC : Bound d C)
    (agree : ∀ x y, falsifies C x → falsifies C y → (∀ z ∈ U, x z = y z) → x = y) :
    ∃ k, k+1 = 2 * 2^U.card ∧ L.Append C k := by
  induction U using Finset.induction_on generalizing n C with
  | empty =>
    refine ⟨1, by simp, L.push hC (.inl ?_)⟩
    by_cases hx : ∃ x, falsifies C x
    · obtain ⟨x,hx⟩ := hx
      obtain ⟨p,hp,he⟩ := cover x
      refine ⟨p,hp,fun y hy => ?_⟩
      rw [agree y x hy hx (by simp)]
      exact he
    · obtain ⟨p,hp,_⟩ := cover (fun _ => false)
      exact ⟨p,hp,fun y hy => False.elim (hx ⟨y,hy⟩)⟩
  | insert z U hz ih =>
    let branch (b : Bool) := insert (literal F (z,!b)) C
    have hb (b : Bool) (x : σ → Bool) :
        falsifies (branch b) x ↔ x z = b ∧ falsifies C x := by
      unfold branch falsifies
      rw [Finset.forall_mem_insert,literal_eval]
      cases b <;> cases x z <;> simp
    have sub {s} (R : Prefix A d s) (b : Bool) :
        ∃ k, k+1 = 2 * 2^U.card ∧ R.Append (branch b) k := by
      refine ih R (branch b) ?_ ?_
      · unfold branch Bound
        rw [Finset.forall_mem_insert]
        exact ⟨(literal_degree F _).trans hd,hC⟩
      intro x y hx hy h
      obtain ⟨hx',hx⟩ := (hb b x).mp hx
      obtain ⟨hy',hy⟩ := (hb b y).mp hy
      apply agree x y hx hy
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hx'.trans hy'.symm
      · exact h t ht'
    obtain ⟨l,hl,R,hR,hl'⟩ := sub L false
    obtain ⟨r,hr,S,hS,hr'⟩ := sub R true
    obtain ⟨T,hT,hroot⟩ := S.push hC (.inr ⟨_,_,hS _ hl',hr',by
      intro x hx
      rw [hb,hb]
      cases x z <;> simp [hx]⟩)
    refine ⟨l+r+1,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hz,pow_succ]
      omega
    · unfold Local.Prefix.Append
      rw [show n+(l+r+1) = n+l+r+1 by omega]
      exact ⟨T,(hR.trans hS).trans hT,hroot⟩

theorem ResPC.complete [Fintype σ] (hd : 1 ≤ d)
    (cover : ∀ x, ∃ p ∈ A, booleanEval p x = 1) :
    ∃ n, n+1 = 2 * 2^Fintype.card σ ∧ Nonempty (ResPC A d n) := by
  let L : Prefix A d 0 := ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨k,hk,R,_,i,hi⟩ := split_all hd cover Finset.univ L ∅ (by simp [Bound])
    (fun _ _ _ _ h => funext fun z => h z (Finset.mem_univ z))
  exact ⟨0+k,by simpa using hk,⟨⟨R.line,R.bound,R.rule,i,by simp [hi,falsifies]⟩⟩⟩

end Ramsey

open Ramsey
namespace BinaryRamsey

theorem Unsat.equations_complete {m d : ℕ} (F : Type) [Field F] (g : RG m)
    (h : Unsat (simple g)) (hd : 1 ≤ d) :
    ∃ n, n+1 = 2 * 2^(3*m*m+1) ∧ Nonempty (ResPC (ramseyInputs (Positions m) F g) d n) := by
  rw [show 3*m*m+1 = Fintype.card (Variable m) by simp [Variable, Position]]
  apply ResPC.complete hd
  intro a
  have hv : ∃ C, IsInput (simple g) C ∧ ¬Sat a C := by
    by_contra! hs
    exact h ⟨a,hs⟩
  obtain ⟨_,⟨i,j,hij,x,y,rfl⟩,hc⟩ := hv
  refine ⟨ramseyInput g i j x y, ⟨i,j,hij.ne,x,y,rfl⟩,?_⟩
  rw [booleanEval_ramseyInput,ite_eq_left ((sat_clause g a i j x y).mp hc)]

end BinaryRamsey
