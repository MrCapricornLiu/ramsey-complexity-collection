module
public import Ramsey.Local.Dag

@[expose] public section

/-! # Search trees with polynomial queries on Boolean inputs

The leaf budget counts only reachable leaves. Empty branches may be
pruned. Every nonempty leaf gives one input falsified throughout it.
-/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey.Local

abbrev Bits (σ : Type) := σ → Bool
abbrev Query (σ : Type) := MvPolynomial σ (ZMod 2)

inductive Tree {σ : Type} (A : Set (Query σ)) (d : ℕ) :
    Set (Bits σ) → ℕ → Prop
  | dead : Tree A d ∅ 0
  | leaf {S : Set (Bits σ)} {P : Query σ} (hp : P ∈ A)
      (hs : ∀ x ∈ S, booleanEval P x = 1) : Tree A d S 1
  | fork {S : Set (Bits σ)} {P : Query σ} {l r : ℕ}
      (hd : P.totalDegree ≤ d)
      (left : Tree A d {x ∈ S | booleanEval P x = 0} l)
      (right : Tree A d {x ∈ S | booleanEval P x ≠ 0} r) :
      Tree A d S (l+r)
  | weaken {S : Set (Bits σ)} {l r : ℕ} (h : Tree A d S l) (hle : l ≤ r) :
      Tree A d S r

namespace Tree
variable {σ : Type} {A : Set (Query σ)} {d l r : ℕ} {S : Set (Bits σ)}

theorem empty (h : ¬S.Nonempty) : Tree A d S l :=
  Set.not_nonempty_iff_eq_empty.mp h ▸ Tree.dead.weaken (Nat.zero_le _)

theorem split_on (test : Bits σ → Prop) (e : ∃ P : Query σ, P.totalDegree ≤ d ∧
    ∀ x, booleanEval P x ≠ 0 ↔ test x)
    (hl : Tree A d {x ∈ S | ¬ test x} l)
    (hr : Tree A d {x ∈ S | test x} r) : Tree A d S (l+r) := by
  obtain ⟨P,hd,he⟩ := e
  refine fork hd ?_ ?_
  · have e' (x) : booleanEval P x = 0 ↔ ¬ test x := by simp [← he]
    simpa only [e'] using hl
  · simpa only [he] using hr

end Tree
end Ramsey.Local
