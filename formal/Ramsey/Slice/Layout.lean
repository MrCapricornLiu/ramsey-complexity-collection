module
public import Ramsey.Slice.Potential
public import Ramsey.Slice.Mask

/-! # Reading the off-diagonal certificate from a graph -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset
namespace Ramsey.Slice
open Parity (K Func)

abbrev Slots (I J : Type) := (I ⊕ J) ⊕ Unit

variable {I J X A : Type} {m : ℕ} {g : RG m}
    {C : X → I → Bool} {E : Rel (J × X)}

structure Layout (g : RG m) (C : X → I → Bool) (E : Rel (J × X)) where
  row : I → Bool → Vert m
  col : J → X → Vert m
  rr : ∀ x i k, i ≠ k → edge g (row i (C x i)) (row k (C x k)) = true
  cc : ∀ y, Accept E y → ∀ j k, j ≠ k → edge g (col j (y j)) (col k (y k)) = true
  rc : ∀ x i j, edge g (row i (C x i)) (col j x) = true
  same : ∀ x, Accept E (fun _ => x)
  witness : ∀ x y, Accept E y → (∃ j, y j ≠ x) → ∃ w,
    (∀ i, edge g (row i (C x i)) w = true) ∧ ∀ j, edge g (col j (y j)) w = true

namespace Layout

variable (L : Layout g C E)

def tuple (x : X) (y : J → X) (w : Vert m) : Slots I J → Vert m
  | .inl (.inl i) => L.row i (C x i)
  | .inl (.inr j) => L.col j (y j)
  | .inr _ => w

abbrev Data (m : ℕ) (I J : Type) := Coeff (Slots I J) (Vert m)

/-- Both orientations use exactly the same two labels. -/
def entry (c : Data m I J) (j : J) (i : I) (b : Bool) (z : X) : K :=
  c (.inl (.inl i)) (.inl (.inr j)) (L.row i b) (L.col j z) +
  c (.inl (.inr j)) (.inl (.inl i)) (L.col j z) (L.row i b)

theorem rev {u v : Vert m} (h : edge g u v = true) : edge g v u = true :=
  (show edge g v u = edge g u v from Bool.xor_comm _ _).trans h

variable [Fintype I] [Fintype J]

def piece (c : Data m I J) (x : X) (j : J) (z : X) := ∑ i, L.entry c j i (C x i) z

omit [Fintype J] in
theorem agree {c : Data m I J} (hc : Legal g c) (x : X) (j : J) :
    L.piece c x j x = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [entry,hc _ _ _ _ (.inr (L.rc x i j)),hc _ _ _ _ (.inr (rev (L.rc x i j))),add_zero]

theorem evaluate {c : Data m I J} (hc : Legal g c) (x : X) (y : J → X)
    (hy : Accept E y) {w : Vert m} (hr : ∀ i, edge g (L.row i (C x i)) w = true)
    (hb : ∀ j, edge g (L.col j (y j)) w = true) :
    total c (L.tuple x y w) = ∑ j, L.piece c x j (y j) := by
  have hrr (i k) : c (.inl (.inl i)) (.inl (.inl k))
      (L.row i (C x i)) (L.row k (C x k)) = 0 := by
    by_cases e : i = k
    · subst k; exact hc _ _ _ _ (.inl rfl)
    exact hc _ _ _ _ (.inr (L.rr x i k e))
  have hcc (j k) : c (.inl (.inr j)) (.inl (.inr k))
      (L.col j (y j)) (L.col k (y k)) = 0 := by
    by_cases e : j = k
    · subst k; exact hc _ _ _ _ (.inl rfl)
    exact hc _ _ _ _ (.inr (L.cc y hy j k e))
  have hrw (i) : c (.inl (.inl i)) (.inr ()) (L.row i (C x i)) w = 0 :=
    hc _ _ _ _ (.inr (hr i))
  have hwr (i) : c (.inr ()) (.inl (.inl i)) w (L.row i (C x i)) = 0 :=
    hc _ _ _ _ (.inr (rev (hr i)))
  have hcw (j) : c (.inl (.inr j)) (.inr ()) (L.col j (y j)) w = 0 :=
    hc _ _ _ _ (.inr (hb j))
  have hwc (j) : c (.inr ()) (.inl (.inr j)) w (L.col j (y j)) = 0 :=
    hc _ _ _ _ (.inr (rev (hb j)))
  have hww : c (.inr ()) (.inr ()) w w = 0 := hc _ _ _ _ (.inl rfl)
  simp [total,Fintype.sum_sum_type,tuple,hrr,hcc,hrw,hwr,hcw,hwc,hww,piece,entry,
    sum_add_distrib]
  rw [sum_comm,add_comm]
  congr 1
  rw [sum_comm]

end Layout
end Ramsey.Slice
