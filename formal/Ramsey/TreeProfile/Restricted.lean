module
public import Ramsey.TreeProfile.Diagonal
public import Ramsey.TreeProfile.Weight

/-! # The size bound on a one-hot clique -/

@[expose] public section
noncomputable section
open Function Finset Filter BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical BigOperators

namespace Ramsey.TreeProfile

variable {m h : ℕ} {G : SimpleGraph (Vertex m)} {S : Finset (Branch.Variable m)}
  {C : Branch.Clause m} {n d : ℕ} {X : Hole h → Vertex m}

/-- A clique on which a bit can identify at most one of the vertices. -/
structure OneHot (G : SimpleGraph (Vertex m)) (X : Hole h → Vertex m) : Prop where
  edge : ∀ u v, u ≠ v → G.Adj (X u) (X v)
  single : ∀ r u v, X u r = true → X v r = true → u = v

def read (X : Hole h → Vertex m) (v : Position m → Hole h) : Branch.Assignment m :=
  fun z => X (v z.1) z.2

def rejects (s : State m h) (X : Hole h → Vertex m) (C : Branch.Clause m) : Prop :=
  ∀ v, s.valid v → ¬ Branch.Sat (read X v) C

theorem OneHot.no_input (hx : OneHot G X) {s : State m h}
    (hs : s.used.card < h) (hi : Branch.IsInput G C) : ¬ rejects s X C := by
  obtain ⟨i,j,hij,x,y,hn,rfl⟩ := hi
  intro hr
  obtain ⟨v,hv,hne⟩ := State.separate hs hij.ne
  obtain ⟨he,hf⟩ := (Branch.sat_clause _ _ _ _ _).mp (hr v hv)
  change X (v i) = x at he
  change X (v j) = y at hf
  rw [← he,← hf] at hn
  exact hn (hx.edge _ _ hne)

theorem OneHot.weight_le (hx : OneHot G X) (hh : 0 < h) (tree : Branch.LiteralTree G S C d n)
    (s : State m h) (hr : rejects s X C) : s.weight ≤ n * h^(3*m-h) := by
  induction tree generalizing s with
  | input hi =>
    have hs : h ≤ s.used.card := le_of_not_gt fun e => hx.no_input e hi hr
    rw [one_mul]
    exact State.weight_bound hh hs
  | @resolve _ A B _ l r z _ _ _ _ left right =>
    apply le_trans _ (Nat.mul_le_mul_right (h^(3*m-h)) (Nat.le_succ (l+r)))
    rw [add_mul]
    apply s.query z.1 (fun q => X q z.2) (hx.single z.2)
    · intro t ht
      apply left t
      intro v hv
      obtain ⟨hv',he⟩ := ht v hv
      exact false_left (z := z) (hr _ hv') he
    · intro t ht
      apply right t
      intro v hv
      obtain ⟨hv',he⟩ := ht v hv
      exact false_right (z := z) (hr _ hv') he

theorem OneHot.size (hx : OneHot G X) (hh : 0 < h) (hm : h ≤ 3*m)
    (tree : Branch.LiteralTree G S ∅ d n) : h^h ≤ n := by
  have hle := hx.weight_le hh tree (start m hh)
    (fun _ _ => by simp [Branch.Sat])
  rw [start_weight] at hle
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hh (3*m-h))
  rw [← pow_add,Nat.add_sub_of_le hm]
  exact hle

end Ramsey.TreeProfile
