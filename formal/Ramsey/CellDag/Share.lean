module
public import Ramsey.CellDag.Choose

/-! # Fixing the costs of all child regions before the lookup -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey

variable {m n k l : ℕ} {g : RG m} {L : Rows g n} {S : Set (Assignment m)} {α : Type}

theorem collect (A : Finset α) (D : α → Set (Assignment m))
    (h : ∀ j ∈ A, Solve L (D j) l) (p : ℕ) (R : Rows g p) (hr : L.Extends R) :
    ∃ q ≤ p+A.card*l, ∃ X : Rows g q, R.Extends X ∧ ∀ j ∈ A, Stored X (D j) := by
  induction A using Finset.induction_on generalizing p with
  | empty => exact ⟨p,Nat.le_add_right _ _,R,fun _ e => e,by simp⟩
  | @insert a A ha ih =>
    obtain ⟨q,hq,Q,hQ,hD⟩ := ih (fun j hj => h j (mem_insert_of_mem hj)) p R hr
    obtain ⟨t,ht,X,hX,hx⟩ := h a (mem_insert_self _ _) Q (hr.trans hQ)
    refine ⟨t,?_,X,hQ.trans hX,?_⟩
    · rw [card_insert_of_notMem ha,add_mul,one_mul]
      omega
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hx
    exact (hD j hj).later hX

theorem share [Fintype α] (D : α → Set (Assignment m))
    (h : ∀ j, Solve L (D j) l)
    (hc : ∀ p, ∀ R : Rows g p, L.Extends R → (∀ j, Stored R (D j)) → Solve R S k) :
    Solve L S (Fintype.card α*l+k) := by
  intro p R hr
  obtain ⟨q,hq,Q,hQ,hD⟩ := collect univ D (fun j _ => h j) p R hr
  rw [card_univ] at hq
  obtain ⟨t,ht,X,hX,hx⟩ := hc _ Q (hr.trans hQ) (fun j => hD _ (mem_univ j)) Q (fun _ h => h)
  exact ⟨t,by omega,X,hQ.trans hX,hx⟩

end Ramsey.CellDag
