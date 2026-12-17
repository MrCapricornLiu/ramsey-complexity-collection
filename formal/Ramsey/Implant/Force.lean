module
public import Ramsey.Implant.Shuffle

/-! # Put a prescribed set of singleton labels in a color class by finitely many permutations -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {ι X : Type} [DecidableEq ι] {J : Finset ι}


abbrev Adjust (J : Finset ι) := ι → Pattern J × Pattern J

abbrev Options (J : Finset ι) (X : Type) := Pattern J × (ι → Option X) × Adjust J

def change (z : X) (w : ι → Option X) (d : Adjust J) : Mask ι X (Pattern J) :=
  fun i x => if ¬ordinary J z i x then (d i).1
    else if w i = some x then (d i).2 else fun _ => false

def shift (a : Mask ι X (Pattern J)) : Equiv.Perm (Pair J X) := by
  let f := fun p : Pair J X => (p.1, fun i x j => xor (p.2 i x j) (a i x j))
  apply Involutive.toPerm f
  intro p
  apply Prod.ext
  · rfl
  funext i x j
  simp [f]

def monochrome (q : Pattern J) (M : Mask ι X (Pattern J)) (i : ι) (x : X) :=
  M i x = q

omit [DecidableEq ι] in
theorem force (hj : J.Nonempty) (p : Pair J X) (z : X) (q : Pattern J) (w : ι → Option X) :
    ∃ d : Adjust J, chosen z p.2 q w = monochrome q (shift (change z w d) p).2 := by
  let q' : Pattern J := fun j => !(q j)
  have hne : q' ≠ q := by
    obtain ⟨j,hj⟩ := hj
    intro h
    let u : ↥J := ⟨j,hj⟩
    have hh : (!(q u)) = q u := congrFun h u
    cases h' : q u <;> simp [h'] at hh
  let d : Adjust J := fun i => (fun j => xor (p.2 i z j) (q' j),
    fun j => xor (p.2 i ((w i).getD z) j) (q j))
  refine ⟨d,?_⟩
  funext i x
  have he : (shift (change z w d) p).2 i x =
      if ¬ordinary J z i x then q' else if w i = some x then q else p.2 i x := by
    funext j
    change xor (p.2 i x j) (change z w d i x j) = _
    by_cases ho : ordinary J z i x
    · by_cases hw : w i = some x <;> simp [change,d,ho,hw]
    · have hx : x = z := (not_not.mp ho).2
      subst x
      simp [change,d,ho]
  by_cases ho : ordinary J z i x
  · by_cases hw : w i = some x <;> simp [monochrome,chosen,he,ho,hw]
  · simp [monochrome,chosen,he,ho,hne]

variable {b : ℕ}

def misses (q : Pattern J) (p : Pair J (Vert b)) : Prop :=
  ¬ ∀ (F : Type) [Field F], ∀ S : Finset ι, S.card ≤ b/8 →
    Regular (rm F (b/32)) (active (graph p.1) (monochrome q p.2)) S

theorem witness (hj : J.Nonempty) (p : Pair J (Vert b)) (z : Vert b)
    (hf : ¬uniform p.1 z p.2) :
    ∃ u : Options J (Vert b), misses u.1 (shift (change z u.2.1 u.2.2) p) := by
  by_contra h
  apply hf
  intro F _ q w S hs
  obtain ⟨d,hd⟩ := force hj p z q w
  have hr : ¬misses q (shift (change z w d) p) := fun hx => h ⟨(q,w,d),hx⟩
  rw [hd]
  exact (not_not.mp hr) F S hs

end Ramsey.Implant
