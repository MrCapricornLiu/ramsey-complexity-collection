module
public import Ramsey.Window.Pairs
public import Ramsey.Redundant.Restrict

/-! # Affine involutions on vertex names -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open Parity (triple coord coord_V one_V)
open Local (left right)

variable {m : ℕ}

def valBit (b : Bool) : K := if b then 1 else 0

/-- An affine Boolean test, applied to either member of a comparison. -/
structure Test (A : Vert m → Bool) : Prop where
  linear : ∀ u v w, A (triple u v w) = xor (xor (A u) (A v)) (A w)
  lhs : (fun z => valBit (A (left z))) ∈ V (Pair m) 1
  rhs : (fun z => valBit (A (right z))) ∈ V (Pair m) 1

theorem constant (b : Bool) : Test (fun _ : Vert m => b) := by
  cases b
  · exact ⟨fun _ _ _ => rfl,zero_mem _,zero_mem _⟩
  · exact ⟨fun _ _ _ => rfl,one_V _ _,one_V _ _⟩

theorem column (i : Fin m) : Test (fun x : Vert m => x i) :=
  ⟨fun _ _ _ => rfl,coord_V (σ:=Pair m) (.inl i),coord_V (σ:=Pair m) (.inr i)⟩

variable {A B : Vert m → Bool}

theorem Test.add (h : Test A) (k : Test B) : Test (fun x => xor (A x) (B x)) := by
  have bit : ∀ a b, valBit (xor a b) = valBit a + valBit b := by decide
  constructor
  · intro u v w
    rw [h.linear,k.linear]
    exact (by decide : ∀ a b c d e f : Bool,
      xor (xor (xor a b) c) (xor (xor d e) f) = xor (xor (xor a d) (xor b e)) (xor c f))
      _ _ _ _ _ _
  · simp only [bit]
    exact add_mem h.lhs k.lhs
  · simp only [bit]
    exact add_mem h.rhs k.rhs

theorem one_two {u v w : Vert m} (huv : u ≠ v) (huw : u ≠ w) :
    ∃ A : Vert m → Bool, Test A ∧ A u = false ∧ A v = true ∧ A w = true := by
  have two {x : Vert m} (h : u ≠ x) :
      ∃ B : Vert m → Bool, Test B ∧ B u = false ∧ B x = true := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨_,(column i).add (constant (u i)),by simp,
      by cases ha : x i <;> cases hb : u i <;> simp_all⟩
  obtain ⟨A,hA,ha,hb⟩ := two huv
  obtain ⟨B,hB,hc,hd⟩ := two huw
  cases he : A w
  · cases hf : B v
    · exact ⟨_,hA.add hB,by simp [ha,hc],by simp [hb,hf],by simp [he,hd]⟩
    · exact ⟨_,hB,hc,hf,hd⟩
  · exact ⟨_,hA,ha,hb,he⟩

def shift (A : Vert m → Bool) (u v x : Vert m) : Vert m :=
  if A x then triple u v x else x

theorem shift_test (h : Test A) (u v : Vert m) (j : Fin m) :
    Test (fun x => shift A u v x j) := by
  by_cases e : u j = v j
  · have he : (fun x => shift A u v x j) = (fun x => x j) := by
      funext x; cases ha : A x <;> simp [shift,ha,triple,e]
    rw [he]
    exact column j
  · have he : (fun x => shift A u v x j) = (fun x => xor (A x) (x j)) := by
      funext x
      cases ha : A x <;> cases hu : u j <;> cases hv : v j <;>
        simp_all [shift,triple]
    rw [he]
    exact h.add (column j)

theorem shifted {u v : Vert m} (h : A u = true) : shift A u v u = v := by
  funext i
  simp [shift,h,triple,Bool.xor_comm]

theorem twice (u v x : Vert m) : triple u v (triple u v x) = x := by
  funext i
  exact (by decide : ∀ a b : Bool, xor a (xor a b) = b) _ _

theorem shift_inv (h : Test A) {u v : Vert m} (e : A u = A v) :
    Involutive (shift A u v) := by
  intro x
  cases hx : A x <;> simp [shift,hx,h.linear,e,twice]

def pairAct (f : Vert m → Vert m) (z : Point m) := pt (f (left z)) (f (right z))

theorem shift_mem {u v : Vert m} {r : ℕ} (h : Test A)
    {g : Point m → K} (hg : g ∈ symmetric m r) :
    (g ∘ pairAct (shift A u v)) ∈ symmetric m r := by
  constructor
  · refine Redundant.pull_V _ ?_ hg.1
    rintro (j|j)
    · exact (shift_test h u v j).lhs
    · exact (shift_test h u v j).rhs
  · intro z
    have he : pairAct (shift A u v) (rev z) = rev (pairAct (shift A u v) z) :=
      (rev_pt _ _).symm
    exact (congrArg g he).trans (hg.2 _)

end Ramsey.Window
