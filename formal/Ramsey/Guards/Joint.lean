module
public import Ramsey.Guards.Frame

/-! # Conditional mass of an ordered completion -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical BigOperators
namespace Ramsey.Guards

variable {h q : ℕ} {I Z : Type} [LinearOrder I] [Fintype Z] [DecidableEq Z]

theorem add_point (hh : 0 < h) (f : Addr h → Addr q) (e : I ↪ Z)
    (P : (Z → Cell h q) → Prop)
    {S : Finset I} {i : I} (hi : i ∉ S)
    (hp : ∀ x p, P (update x (e i) p) ↔ P x) :
    (𝔼 x, mark (P x ∧ Fits f (insert i S) (x ∘ e))) =
      (𝔼 x, mark (P x ∧ Fits f S (x ∘ e))) * stepProb h q S.card := by
  have := cells_nonempty h q hh
  rw [avg_update (e i), expect_mul]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [hp, mark_and (P x)]
  rw [← mul_expect]
  have he (p : Cell h q) (j : I) (hj : j ∈ S) :
      (update x (e i) p ∘ e) j = (x ∘ e) j := by
    have hn : e j ≠ e i := fun eq => hi (e.injective eq ▸ hj)
    simp only [comp_apply, update_of_ne hn]
  rw [insertion_avg hh f hi (x ∘ e) (fun p => update x (e i) p ∘ e) he
    (fun p => update_self _ _ _), mul_assoc]

variable [Fintype I]

/-- If an event already fixes a valid partial choice and ignores the
remaining sampled points, its joint mass with the full choice is exact. -/
theorem joint_mass (hh : 0 < h) (f : Addr h → Addr q) (e : I ↪ Z)
    (P : (Z → Cell h q) → Prop) (S : Finset I)
    (hs : ∀ x, P x → Fits f S (x ∘ e))
    (hp : ∀ i ∉ S, ∀ x p, P (update x (e i) p) ↔ P x) :
    (𝔼 x, mark (P x ∧ Fits f univ (x ∘ e))) * mass h q S.card =
      (𝔼 x, mark (P x)) * mass h q (Fintype.card I) := by
  have hd (D : Finset I) (hd : Disjoint D S) :
      (𝔼 x, mark (P x ∧ Fits f (D ∪ S) (x ∘ e))) * mass h q S.card =
        (𝔼 x, mark (P x)) * mass h q (D ∪ S).card := by
    induction D using Finset.induction_on with
    | empty =>
      have he (x : Z → Cell h q) : (P x ∧ Fits f S (x ∘ e)) ↔ P x :=
        ⟨And.left, fun hx => ⟨hx,hs x hx⟩⟩
      simp only [empty_union, he]
    | insert i D hi ih =>
      rw [disjoint_insert_left] at hd
      have hn : i ∉ D ∪ S := fun h => (mem_union.mp h).elim hi hd.1
      rw [insert_union, add_point hh f e P hn (hp i hd.1),
        card_insert_of_notMem hn, mul_right_comm, ih hd.2,
        show mass h q ((D ∪ S).card+1) = mass h q (D ∪ S).card *
          stepProb h q (D ∪ S).card by exact prod_range_succ _ _, mul_assoc]
  have he : Sᶜ ∪ S = univ := by ext; simp [em,or_comm]
  simpa [he] using hd Sᶜ disjoint_compl_left

theorem single_mass (hh : 0 < h) (f : Addr h → Addr q) (e : I ↪ Z) :
    (𝔼 x : Z → Cell h q, mark (Fits f univ (x ∘ e))) = mass h q (Fintype.card I) := by
  have := cells_nonempty h q hh
  have h₀ : mass h q 0 = 1 := by simp [mass]
  simpa [h₀] using joint_mass hh f e (fun _ => True) ∅
    (fun _ _ => by simp [Fits]) (fun _ _ _ _ => Iff.rfl)


end Ramsey.Guards
