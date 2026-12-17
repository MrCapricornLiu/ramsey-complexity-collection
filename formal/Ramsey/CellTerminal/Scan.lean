module
public import Ramsey.CellDag.GridGoal

/-! # Scanning cached predicates with a continuation on the misses -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellTerminal
open BinaryRamsey Local CellDag
open Parity (K V Func V_mono mul_V one_V)

variable {m n k : ℕ} {g : RG m} {L : Rows g n} {S U : Set (Assignment m)}

/-- The values of an indicator are prescribed only on the current branch. -/
def Testable (S : Set (Assignment m)) (P : Assignment m → Prop) : Prop :=
  ∃ f ∈ V (Variable m) (degree m), ∀ x ∈ S, f x = if P x then 1 else 0

theorem Testable.sub {P : Assignment m → Prop} (h : Testable S P) (hs : U ⊆ S) :
    Testable U P := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun x hx => he x (hs hx)⟩

theorem Testable.closed_miss {P : Assignment m → Prop} (h : Testable S P)
    (hs : Closed S) : Closed {x | x ∈ S ∧ ¬P x} := by
  intro z hz
  by_cases hm : z ∈ S
  · have hp : P z := by_contra fun hn => hz ⟨hm,hn⟩
    obtain ⟨f,hf,he⟩ := h
    refine ⟨1-f,Submodule.sub_mem _ (one_V _ _) hf,?_,?_⟩
    · rw [Pi.sub_apply,he z hm,ite_eq_left hp,Pi.one_apply,sub_self]
    · rintro x ⟨hx,hn⟩
      rw [Pi.sub_apply,he x hx,ite_eq_right hn,Pi.one_apply,sub_zero]
  · obtain ⟨f,hf,he,h₁⟩ := hs z hm
    exact ⟨f,hf,he,fun x hx => h₁ x hx.1⟩

/-- A hit reuses one stored line. A miss restricts the branch by a
degree-bounded indicator. Each joining step adds at most one line. -/
theorem scan {ι : Type} (P : ι → Assignment m → Prop) (A : Finset ι)
    (hs : Closed S) (stored : ∀ i ∈ A, Stored L {x | P i x})
    (test : ∀ i ∈ A, Testable S (P i))
    (next : ∀ U ⊆ S, Closed U → (∀ x ∈ U, ∀ i ∈ A, ¬P i x) → Solve L U k) :
    Solve L S (k + A.card) := by
  induction A using Finset.induction_on generalizing S with
  | empty =>
    rw [card_empty,add_zero]
    exact next S Set.Subset.rfl hs (by simp)
  | insert i A hi ih =>
    let U := {x | x ∈ S ∧ ¬P i x}
    have hu : U ⊆ S := fun _ h => h.1
    have hu' : Closed U := (test i (mem_insert_self _ _)).closed_miss hs
    have miss : Solve L U (k + A.card) := by
      refine ih hu' (fun j hj => stored j (mem_insert_of_mem hj))
        (fun j hj => (test j (mem_insert_of_mem hj)).sub hu) ?_
      intro W hw hw' hm
      apply next W (hw.trans hu) hw'
      intro x hx j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact (hw hx).2
      · exact hm _ hx j hj
    have join : Solve L S (0 + (k + A.card) + 1) := Solve.join hs (stored i (mem_insert_self _ _)).free miss
      (fun x hx => or_iff_not_imp_left.mpr (fun hn => ⟨hx,hn⟩))
    rw [card_insert_of_notMem hi,← add_assoc]
    rwa [zero_add] at join

end Ramsey.CellTerminal
