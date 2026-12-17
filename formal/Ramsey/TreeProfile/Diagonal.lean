module
public import Ramsey.TreeProfile.Goal

/-! # Counting diagonal assignments and routing one literal -/

@[expose] public section
noncomputable section
open Function Finset Filter BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical BigOperators

namespace Ramsey.TreeProfile

variable {m : ℕ} {G : SimpleGraph (Vertex m)} {S : Finset (Branch.Variable m)}
  {C A B : Branch.Clause m} {d n : ℕ}

theorem false_premise {a : Branch.Assignment m} {z : Branch.Variable m} {v : Bool}
    (hf : ¬ Branch.Sat a (A ∪ B)) (hv : a z ≠ v) :
    ¬ Branch.Sat a (insert ({z},v) A) := by
  rw [Branch.sat_union] at hf
  rw [Branch.sat_insert]
  exact fun h => h.elim (by simpa [Branch.Holds,bit_inj] using hv) (fun ha => hf (.inl ha))

theorem false_left {a : Branch.Assignment m} {z : Branch.Variable m}
    (hf : ¬ Branch.Sat a (A ∪ B)) (hv : a z = true) :
    ¬ Branch.Sat a (insert ({z},false) A) :=
  false_premise hf (by simp [hv])

theorem false_right {a : Branch.Assignment m} {z : Branch.Variable m}
    (hf : ¬ Branch.Sat a (A ∪ B)) (hv : a z = false) :
    ¬ Branch.Sat a (insert ({z},true) B) :=
  false_premise (show ¬ Branch.Sat a (B ∪ A) by rwa [union_comm]) (by simp [hv])

def diagonal (x : Vertex m) : Branch.Assignment m := fun z => x z.2

def missed (C : Branch.Clause m) : Finset (Vertex m) :=
  univ.filter fun x => ¬ Branch.Sat (diagonal x) C

@[simp] theorem mem_missed {x : Vertex m} :
    x ∈ missed C ↔ ¬ Branch.Sat (diagonal x) C := by simp [missed]

theorem size_positive (t : Branch.LiteralTree G S C d n) : 0 < n := by
  cases t <;> omega

theorem missed_bound (t : Branch.LiteralTree G S C d n) : (missed C).card ≤ n := by
  induction t with
  | input hi =>
    obtain ⟨i,j,_,x,y,_,rfl⟩ := hi
    have hs : missed (Branch.clause i j x y) ⊆ {x} := by
      intro u hu
      exact mem_singleton.mpr ((Branch.sat_clause _ _ _ _ _).mp (mem_missed.mp hu)).1
    exact (card_le_card hs).trans_eq (card_singleton _)
  | @resolve _ A B _ _ _ z _ _ _ _ hl hr =>
    have hs : missed (A ∪ B) ⊆
        missed (insert ({z},false) A) ∪ missed (insert ({z},true) B) := by
      intro u hu
      have hf := mem_missed.mp hu
      cases he : diagonal u z with
      | false => exact mem_union_right _ (mem_missed.mpr (false_right hf he))
      | true => exact mem_union_left _ (mem_missed.mpr (false_left hf he))
    exact (card_le_card hs).trans ((card_union_le _ _).trans ((Nat.add_le_add hl hr).trans
      (Nat.le_succ _)))

theorem diagonal_bound (t : Branch.LiteralTree G S ∅ d n) : 2^m ≤ n := by
  have he : missed (∅ : Branch.Clause m) = univ := by
    ext x
    simp [Branch.Sat]
  have h := missed_bound t
  rw [he,card_univ] at h
  simpa [Vertex] using h

end Ramsey.TreeProfile
