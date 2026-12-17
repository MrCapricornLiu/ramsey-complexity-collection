module
public import Ramsey.CellDag.Share

/-! # Branch on the membership patterns of one short segment -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey CellTree

variable {m n w : ℕ} {g : RG m} {L : Rows g n} {S : Set (Assignment m)}
    {J : Bool → Finset (Vert m)}

abbrev Pattern (a : ℕ) := Finset (Fin a)

def members {a : ℕ} (I : Fin a → Finset (Vert m)) (v : Vert m) : Pattern a :=
  univ.filter fun j => v ∈ I j

def UniformOn {a : ℕ} (I : Fin a → Finset (Vert m)) (B : Finset (Position m))
    (D : Set (Assignment m)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i ∈ B, members I (atName i x) = members I (atName i y)

theorem lookup_step (b a : ℕ) :
    2*2^a*(2^((a+2)*b)-1+1)+1 ≤ 2^((a+2)*(b+1))-1 := by
  have hp : 1 ≤ 2^a * 2^((a+2)*b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow,mul_add (a+2),mul_one,pow_add,
    pow_add 2 a 2]
  apply Nat.le_sub_of_add_le
  nlinarith

theorem lookup {a : ℕ} (hd : 1 ≤ degree m) (hv : Stored L ∅) (hJ : Halves J)
    (I : Fin a → Finset (Vert m)) (B : Finset (Position m)) (hs : Closed S)
    (base : ∀ D ⊆ S, UniformOn I B D → Stored L D) :
    Solve L S (2^((a+2)*B.card)-1) := by
  induction B using Finset.induction_on generalizing S with
  | empty =>
    simp only [card_empty,mul_zero,pow_zero,Nat.sub_self]
    exact (base S Set.Subset.rfl (by simp [UniformOn])).free
  | @insert i B hi ih =>
    let p := fun (z : Pattern a) (v : Vert m) => members I v = z
    have hp : Cases L S i univ p (fun _ => 2^((a+2)*B.card)-1) := by
      intro z _ D ds hD hz
      refine ih hD (fun U ud hu => base U (ud.trans ds) ?_)
      intro x hx y hy j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact (hz x (ud hx)).trans (hz y (ud hy)).symm
      exact hu x hx y hy _ hj
    refine (fixed_price hd hv hs hJ i univ p (fun x _ => ⟨_,mem_univ _,rfl⟩) hp).more ?_
    rw [card_insert_of_notMem hi,card_univ,Fintype.card_finset,Fintype.card_fin]
    exact lookup_step B.card a

def restrictTo (S : Set (Assignment m)) (I : Fin 10000 → Finset (Vert m))
    (B : Finset (Position m)) (a : B → Fin 10000) : Set (Assignment m) :=
  {x ∈ S | ∀ i : B, atName i x ∈ I (a i)}

theorem closed_rectangle (hd : 1 ≤ degree m) (hs : Closed S)
    {I : Fin 10000 → Finset (Vert m)} (he : ∀ j, Interp (degree m-1) (I j))
    (B : Finset (Position m)) (a : B → Fin 10000) : Closed (restrictTo S I B a) := by
  apply hs.inter
  change Closed {x : Assignment m | ∀ i : B, atName i x ∈ I (a i)}
  refine Closed.family (fun i : B => {x | atName i x ∈ I (a i)}) ?_
  intro i
  have hc := (Closed.top m).restrict hd i (he (a i)) (fun v => v ∈ I (a i)) (fun _ h => h)
  simpa using hc

end Ramsey.CellDag
