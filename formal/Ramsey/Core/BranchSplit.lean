module
public import Ramsey.Core.BranchProof

@[expose] public section

/-! # A selector split with common inputs paid for only once

Derive the same disjunction in both branches, guarded by complementary
selector literals. After removing the selector, eliminate the common
inputs. If those inputs already suffice, omit the split.
-/

noncomputable section
open scoped Classical
namespace Ramsey

open Local (Prefix Bound Line)
open StrictResPC (literal literal_degree literal_eval)

variable {σ I F : Type} [Field F] {a n : ℕ} {A : Set (MvPolynomial σ F)}

private theorem combine_branches (L : Prefix A a n) (y : σ) (ha : 1 ≤ a)
    (P : I → MvPolynomial σ F) (U : Bool → Finset I)
    (he : ∀ i, Encoded (P i) a) (hu : ∀ c, (U c).Nonempty)
    (hin : ∀ c, ∀ i ∈ U c, ∃ p ∈ A, ∀ x, x y = c → booleanEval (P i) x = 1 →
      booleanEval p x = 1)
    (C : Line σ F) (hC : Bound a C)
    (hc : ∀ x, falsifies C x → ∃ i ∈ U (x y), booleanEval (P i) x = 1) :
    L.Append C (2 * ((U false).card + (U true).card) - 1) := by
  let G (c : Bool) := insert (literal F (y,!c)) C
  have hg (c : Bool) (x : σ → Bool) : falsifies (G c) x ↔ x y = c ∧ falsifies C x := by
    unfold G falsifies
    rw [Finset.forall_mem_insert,literal_eval]
    cases c <;> cases x y <;> simp
  have hd (c : Bool) : Bound a (G c) := by
    unfold G Bound
    rw [Finset.forall_mem_insert]
    exact ⟨(literal_degree F _).trans ha,hC⟩
  have branch {l : ℕ} (R : Prefix A a l) (c : Bool) :
      R.Append (G c) (2 * (U c).card - 1) := by
    apply R.guarded_cover P (U c) (hd c) (hu c) (fun i _ => he i)
    · intro i hi
      obtain ⟨p,hp,h⟩ := hin c i hi
      exact ⟨p,hp,fun x hx => h x ((hg c x).mp hx).1⟩
    · intro x hx
      obtain ⟨hy,hx'⟩ := (hg c x).mp hx
      rw [← hy]
      exact hc x hx'
  obtain ⟨R,hR,h₀⟩ := branch L false
  obtain ⟨S,hS,h₁⟩ := branch R true
  obtain ⟨T,hT,hTC⟩ := S.push hC (.inr ⟨_,_,hS _ h₀,h₁,by
    intro x hx
    rw [hg,hg]
    cases x y <;> simp [hx]⟩)
  have h₀' := Finset.card_pos.mpr (hu false)
  have h₁' := Finset.card_pos.mpr (hu true)
  unfold Local.Prefix.Append
  rw [show n + (2 * ((U false).card + (U true).card) - 1) =
    n + (2 * (U false).card - 1) + (2 * (U true).card - 1) + 1 by omega]
  exact ⟨T,(hR.trans hS).trans hT,hTC⟩

/-- Each common test from D is independent of the selector and certifies
one input unconditionally. Tests from U c need to certify an input only
when the selector equals c. The sets are charged with multiplicity. -/
theorem ResPC.selector_cover [DecidableEq σ] (y : σ) (ha : 1 ≤ a)
    (P : I → MvPolynomial σ F) (D : Finset I) (U : Bool → Finset I)
    (he : ∀ i, Encoded (P i) a)
    (hfixed : ∀ i ∈ D, ∀ x c, booleanEval (P i) (Function.update x y c) = 1 →
      booleanEval (P i) x = 1)
    (hd : ∀ i ∈ D, ∃ p ∈ A, ∀ x, booleanEval (P i) x = 1 → booleanEval p x = 1)
    (hin : ∀ c, ∀ i ∈ U c, ∃ p ∈ A, ∀ x, x y = c → booleanEval (P i) x = 1 →
      booleanEval p x = 1)
    (hc : ∀ x, (∃ i ∈ D, booleanEval (P i) x = 1) ∨
      ∃ i ∈ U (x y), booleanEval (P i) x = 1) :
    ∃ n, n+1 ≤ 2 * (D.card + (U false).card + (U true).card) ∧ Nonempty (ResPC A a n) := by
  let L : Prefix A a 0 := ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  suffices ∃ k, k+1 ≤ 2 * (D.card + (U false).card + (U true).card) ∧ L.Append ∅ k by
    obtain ⟨k,hk,R,_,i,hi⟩ := this
    exact ⟨0+k,by omega,⟨⟨R.line,R.bound,R.rule,i,by simp [hi,falsifies]⟩⟩⟩
  have empty : Bound a (∅ : Line σ F) := by simp [Bound]
  have common (i) (hi : i ∈ D) : ∃ p ∈ A, ∀ x, falsifies (∅ : Line σ F) x →
      booleanEval (P i) x = 1 → booleanEval p x = 1 := by
    obtain ⟨p,hp,h⟩ := hd i hi
    exact ⟨p,hp,fun x _ => h x⟩
  by_cases hall : ∀ x, ∃ i ∈ D, booleanEval (P i) x = 1
  · obtain ⟨i,hi,_⟩ := hall (fun _ => false)
    have hD : D.Nonempty := ⟨i,hi⟩
    have hpos := Finset.card_pos.mpr hD
    exact ⟨_,by omega,L.guarded_cover P D empty hD (fun i _ => he i) common (fun x _ => hall x)⟩
  push Not at hall
  obtain ⟨x,hx⟩ := hall
  have hu (c : Bool) : (U c).Nonempty := by
    rcases hc (Function.update x y c) with ⟨i,hi,h⟩ | ⟨i,hi,_⟩
    · exact (hx i hi (hfixed i hi x c h)).elim
    · rw [Function.update_self] at hi
      exact ⟨i,hi⟩
  have hpos := Finset.card_pos.mpr (hu false)
  refine ⟨(2 * ((U false).card + (U true).card) - 1) + 2 * D.card,by omega,?_⟩
  apply L.discharge P D empty (fun i _ => he i) common
  intro C hC _ hrest
  apply combine_branches L y ha P U he hu hin C hC
  intro t ht
  refine (hc t).resolve_left ?_
  rintro ⟨i,hi,h⟩
  exact hrest t ht i hi h

end Ramsey
