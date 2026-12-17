module
public import Ramsey.TreeUpper.Collision

/-! # Weighted descent through the remaining prefix bits -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.TreeUpper
open Palette Palette.Maximum TreeProfile BinaryRamsey.Branch
open BinaryRamsey (Vertex Position)

variable {m : ℕ} {G : SimpleGraph (Vertex m)}
    {S : Finset (Variable m)} {a : Assignment m}

/-- At any prefix its capacity is the number of remaining nominal
colours plus the number of exceptional names in that prefix. -/
theorem overflow (P : Finset (Position m)) (E : Finset (Vertex m)) (c : ℕ)
    (hP : P.card = 2*c+E.card+1) (f : Position m → Bool) (g : Vertex m → Bool) :
    ∃ v, ∃ Q ⊆ cut P f v, Q.card = c+(cut E g v).card+1 := by
  have h₁ := cut_card P f
  have h₂ := cut_card E g
  by_cases h : c + (cut E g false).card < (cut P f false).card
  · exact ⟨false,exists_subset_card_eq h⟩
  exact ⟨true,exists_subset_card_eq (by omega)⟩

/-- For the rows still in P, equal answers on the remaining coordinates
and equal exceptional-name slots suffice for a collision. -/
def Control (G : SimpleGraph (Vertex m)) (S : Finset (Variable m))
    (a : Assignment m) (P : Finset (Position m)) (E : Finset (Vertex m))
    (D : Finset (Fin m)) : Prop :=
  ∀ b, Fits S a b → ∀ i ∈ P, ∀ j ∈ P,
    (∀ r ∈ D, label b i r = label b j r) →
    slot E (label b i) = slot E (label b j) → ¬G.Adj (label b i) (label b j)

/-- Restrict each of the two finite sets by the same answer. -/
theorem Control.descend {P Q : Finset (Position m)} {E : Finset (Vertex m)}
    {D : Finset (Fin m)} {r : Fin m} {v : Bool} {b : Assignment m}
    (h : Control G S a P E (insert r D)) (hb : Fits S a b)
    (hq : Q ⊆ cut P (fun i => b (i,r)) v) :
    Control G (S ∪ P.image (fun i => (i,r))) b Q (cut E (fun x => x r) v) D := by
  intro c hc i hi j hj hd he
  have member (t : Position m) (ht : t ∈ Q) : t ∈ P ∧ label c t r = v := by
    obtain ⟨hp,heq⟩ := mem_filter.mp (hq ht)
    exact ⟨hp,(hc _ (mem_union_right _ (mem_image_of_mem _ hp))).trans heq⟩
  obtain ⟨hi',hri⟩ := member i hi
  obtain ⟨hj',hrj⟩ := member j hj
  refine h c (fun w hw => (hc w (mem_union_left _ hw)).trans (hb _ hw)) i hi' j hj' ?_ ?_
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hri.trans hrj.symm
    exact hd u hu
  rwa [slot_cut E r v hri,slot_cut E r v hrj] at he

/-- The retained rows are trimmed to exactly one more than capacity.
Each prefix stage reads at most that many bits. -/
theorem descend {L : ℕ} (D : Finset (Fin m)) (P : Finset (Position m))
    (E : Finset (Vertex m)) (hE : E.card ≤ L) (hP : P.card = 2^D.card + E.card + 1)
    (h : Control G S a P E D) :
    Budget G S a (2^(2*2^D.card + D.card*(L+1)) * terminal m L) := by
  induction D using Finset.induction_on generalizing E P S a with
  | empty =>
    rw [card_empty,pow_zero,zero_mul,add_zero]
    rw [card_empty,pow_zero] at hP
    have u := end_rows E P (G:=G) (S:=S) (a:=a) (by omega)
      (fun b hb i hi j hj => h b hb i hi j hj (fun r hr => (notMem_empty _ hr).elim))
    exact u.mono ((terminal_mono hE).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  | @insert r D hr ih =>
    rw [card_insert_of_notMem hr,pow_succ'] at hP ⊢
    let T := P.image fun i => (i,r)
    have hT : T.card ≤ P.card := card_image_le
    have step (b) (hb : Fits S a b) :
        Budget G (S ∪ T) b (2^(2*2^D.card + D.card*(L+1)) * terminal m L) := by
      obtain ⟨v,Q,hq,hcard⟩ := overflow P E (2^D.card) hP (fun i => b (i,r)) (fun x => x r)
      exact ih Q (cut E (fun x => x r) v) ((card_filter_le _ _).trans hE) hcard (h.descend hb hq)
    refine (Budget.batch T step).mono ?_
    rw [← mul_assoc,← pow_add,Nat.succ_mul D.card (L+1)]
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Ramsey.TreeUpper
