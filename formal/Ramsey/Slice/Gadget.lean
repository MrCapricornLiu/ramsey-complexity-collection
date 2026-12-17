module
public import Ramsey.Slice.Labels
public import Ramsey.Slice.Layout

/-! # A three-part graph forcing a diagonal on row-column assignments -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Function Finset
namespace Ramsey.Slice

abbrev Witness (B J : Type) := B × J × Bool
abbrev Block (I J X B : Type) := (I × Bool) ⊕ ((J × X) ⊕ Witness B J)

variable {I J X B A : Type} {l m : ℕ} {g : RG m}

structure Design (I J X B A : Type) [Fintype B] [DecidableEq B] (l : ℕ) where
  ι : B ↪ I
  C : X → I → Bool
  far : ∀ x y, x ≠ y → l < (diff (C x ∘ ι) (C y ∘ ι)).card
  graph : Column J X A l

namespace Design
variable [Fintype B] [DecidableEq B] (D : Design I J X B A l)

def matchBit (r : I × Bool) (w : Witness B J) : Prop := r.1 = D.ι w.1 → r.2 = w.2.2

def mismatch (v : J × X) (w : Witness B J) : Prop :=
  v.1 = w.2.1 → D.C v.2 (D.ι w.1) ≠ w.2.2

def link : Rel (Block I J X B)
  | .inl r, .inl s => r.1 ≠ s.1
  | .inl r, .inr (.inl v) | .inr (.inl v), .inl r => r.2 = D.C v.2 r.1
  | .inl r, .inr (.inr w) | .inr (.inr w), .inl r => D.matchBit r w
  | .inr (.inl v), .inr (.inl u) => D.graph.E v u
  | .inr (.inl v), .inr (.inr w) | .inr (.inr w), .inr (.inl v) => D.mismatch v w
  | .inr (.inr w), .inr (.inr z) => w.1 ≠ z.1 ∧ w.2.1 ≠ z.2.1

theorem reverse {u v} (h : D.link u v) : D.link v u := by
  rcases u with r|a|w <;> rcases v with s|c|z <;> first
  | exact h
  | exact Ne.symm h
  | exact D.graph.symm h
  | exact ⟨Ne.symm h.1,Ne.symm h.2⟩

theorem loop (u) : ¬ D.link u u := by
  rcases u with r|v|w
  · exact fun h => h rfl
  · exact D.graph.loop v
  · exact fun h => h.1 rfl

def layout (f : Block I J X B → Vert m)
    (hf : ∀ u v, D.link u v → edge g (f u) (f v) = true) :
    Layout g D.C D.graph.E where
  row i b := f (.inl (i,b))
  col j x := f (.inr (.inl (j,x)))
  rr _ _ _ h := hf _ _ h
  cc _ h _ _ e := hf _ _ (h _ _ e)
  rc _ _ _ := hf _ _ rfl
  same := D.graph.same
  witness x y _ h := by
    obtain ⟨j,hj⟩ := h
    obtain ⟨b,hb⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (D.far (y j) x hj))
    let w : Witness B J := (b,j,D.C x (D.ι b))
    refine ⟨f (.inr (.inr w)),fun i => hf _ _ ?_,fun k => hf _ _ ?_⟩
    · exact fun he => congrArg (D.C x) he
    intro he
    change k = j at he
    subst k
    exact (mem_filter.mp hb).2

end Design
end Ramsey.Slice
