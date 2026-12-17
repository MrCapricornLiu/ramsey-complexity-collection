module
public import Ramsey.Palette.TreePC

@[expose] public section

/-! # Bit search gives regular tree-like resolution

At each node derive a subclause of the disjunction of the path mismatches.
If either child omits the pivot, keep just that proof. Otherwise resolve the
two subclauses. This removes all weakenings, keeps the pivots read-once along
each path, and costs at most one line per search node.
-/

noncomputable section
open Finset Function
namespace BinaryRamsey.Branch

variable {m : ℕ}

/-- A resolution tree deriving `C` with height at most `n` and exactly `k`
nodes. The set `S` forbids pivot reuse down a path. Only singleton pivots
are allowed, and the two premise trees are counted separately. -/
inductive LiteralTree (G : SimpleGraph (Vertex m)) :
    Finset (Variable m) → Clause m → ℕ → ℕ → Prop
  | input {S C n} (h : IsInput G C) : LiteralTree G S C n 1
  | resolve {S A B n l r} (z : Variable m) (hz : z ∉ S)
      (fresh : ∀ v : Bool, ({z},v) ∉ A ∪ B)
      (left : LiteralTree G (insert z S) (insert ({z},false) A) n l)
      (right : LiteralTree G (insert z S) (insert ({z},true) B) n r) :
      LiteralTree G S (A ∪ B) (n+1) (l+r+1)

variable {G : SimpleGraph (Vertex m)} {S : Finset (Variable m)} {a : Assignment m}
    {C : Clause m} {n k : ℕ}

theorem LiteralTree.size_le (t : LiteralTree G S C n k) : k+1 ≤ 2^(n+1) := by
  induction t with
  | @input _ _ n _ =>
    rw [pow_succ]
    have := Nat.two_pow_pos n
    omega
  | resolve _ _ _ _ _ hl hr =>
    rw [pow_succ]
    omega

/-- Dropping a search query frees its pivot and leaves extra depth. -/
theorem LiteralTree.relax (t : LiteralTree G S C n k)
    {T : Finset (Variable m)} {d : ℕ} (hs : T ⊆ S) (hd : n ≤ d) :
    LiteralTree G T C d k := by
  induction t generalizing T d with
  | input h => exact .input h
  | resolve z hz fresh _ _ left right =>
    cases d with
    | zero => omega
    | succ d =>
      exact .resolve z (fun h => hz (hs h)) fresh
        (left (insert_subset_insert z hs) (Nat.le_of_succ_le_succ hd))
        (right (insert_subset_insert z hs) (Nat.le_of_succ_le_succ hd))

def pathClause (a : Assignment m) (S : Finset (Variable m)) : Clause m :=
  S.image fun z => ({z}, !(a z))

theorem path_insert (a : Assignment m) {z : Variable m} (hz : z ∉ S) (v : Bool) :
    pathClause (update a z v) (insert z S) = insert ({z},!v) (pathClause a S) := by
  rw [pathClause, image_insert, update_self, pathClause]
  congr 1
  refine image_congr fun w hw => ?_
  rw [update_of_ne (show w ≠ z from fun e => hz (e ▸ hw))]

private theorem Search.subclause (h : Search G S a n) :
    ∃ k, ∃ C ⊆ pathClause a S, LiteralTree G S C n k := by
  induction h with
  | @leaf S a n i j hij hi hj bad =>
    have block (p : Position m) (hp : ∀ r, (p,r) ∈ S) :
        mismatch p (label a p) ⊆ pathClause a S := by
      intro e he
      obtain ⟨r,_,rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨(p,r),hp r,rfl⟩
    exact ⟨1,_,union_subset (block i hi) (block j hj),.input ⟨i,j,hij,_,_,bad,rfl⟩⟩
  | @split S a n z hz _ _ ihf iht =>
    -- The true branch falsifies the literal (z = false), and conversely.
    obtain ⟨l,D,hD,tD⟩ := iht
    obtain ⟨r,E,hE,tE⟩ := ihf
    rw [path_insert a hz] at hD hE
    by_cases hd : ({z},false) ∈ D
    · by_cases he : ({z},true) ∈ E
      · have hs : D.erase ({z},false) ∪ E.erase ({z},true) ⊆ pathClause a S :=
          union_subset (subset_insert_iff.mp hD) (subset_insert_iff.mp hE)
        refine ⟨l+r+1,_,hs,.resolve z hz ?_ ?_ ?_⟩
        · intro v hv
          obtain ⟨w,hw,eq⟩ := mem_image.mp (hs hv)
          have hwz : w = z := singleton_injective (congrArg Prod.fst eq)
          exact hz (hwz ▸ hw)
        · rwa [insert_erase hd]
        · rwa [insert_erase he]
      · exact ⟨r,E,(subset_insert_iff_of_notMem he).mp hE,
          tE.relax (subset_insert _ _) (Nat.le_succ _)⟩
    · exact ⟨l,D,(subset_insert_iff_of_notMem hd).mp hD,
        tD.relax (subset_insert _ _) (Nat.le_succ _)⟩

/-- A depth-`n` search yields a regular resolution tree, without weakening. -/
theorem Search.literalTree (h : Search G ∅ a n) :
    ∃ k ≤ 2^(n+1) - 1, LiteralTree G ∅ ∅ n k := by
  obtain ⟨k,C,hC,t⟩ := h.subclause
  have hc : C = ∅ := by simpa [pathClause] using hC
  subst C
  have := t.size_le
  exact ⟨k,by omega,t⟩

/-- A line obtained by input or ordinary resolution. The premise containing
the literal `z = false` precedes the one containing `z = true`. -/
def LiteralLine (G : SimpleGraph (Vertex m)) (line : Fin k → Clause m) (i : Fin k) :
    Prop :=
  IsInput G (line i) ∨
    ∃ j k, j < k ∧ k < i ∧ ∃ (A B : Clause m) (z : Variable m),
      (∀ v : Bool, ({z},v) ∉ A ∪ B) ∧ line j = insert ({z},false) A ∧
        line k = insert ({z},true) B ∧ line i = A ∪ B

private theorem LiteralLine.reindex {line : Fin k → Clause m} {line' : Fin n → Clause m}
    {i : Fin k} (h : LiteralLine G line i) (e : Fin k → Fin n) (he : StrictMono e)
    (hl : ∀ j, line' (e j) = line j) : LiteralLine G line' (e i) := by
  unfold LiteralLine
  rw [hl]
  rcases h with h | ⟨j,l,hj,hl',A,B,z,fresh,h₁,h₂,h₃⟩
  · exact .inl h
  · exact .inr ⟨e j,e l,he hj,he hl',A,B,z,fresh,(hl j).trans h₁,(hl l).trans h₂,h₃⟩

/-- Postorder places the subproofs on disjoint intervals and appends the
resolvent. Each occurrence in the tree contributes exactly one line. -/
private theorem LiteralTree.flatten (t : LiteralTree G S C n k) :
    ∃ line : Fin k → Clause m, (∀ i, LiteralLine G line i) ∧ ∃ i, line i = C := by
  induction t with
  | @input _ C _ h => exact ⟨fun _ => C,fun _ => .inl h,0,rfl⟩
  | @resolve _ A B _ l r z _ fresh _ _ left right =>
    obtain ⟨L,hL,i,hi⟩ := left
    obtain ⟨R,hR,j,hj⟩ := right
    let line : Fin (l+r+1) → Clause m :=
      Fin.snoc (α := fun _ => Clause m) (Fin.append L R) (A ∪ B)
    have first (u : Fin l) : line (u.castAdd r).castSucc = L u := by
      simp only [line, Fin.snoc_castSucc, Fin.append_left]
    have second (u : Fin r) : line (u.natAdd l).castSucc = R u := by
      simp only [line, Fin.snoc_castSucc, Fin.append_right]
    have last : line (Fin.last (l+r)) = A ∪ B := Fin.snoc_last _ _
    refine ⟨line, ?_, _, last⟩
    intro u
    induction u using Fin.lastCases with
    | last =>
      have earlier : (i.castAdd r).castSucc < (j.natAdd l).castSucc := by
        change i.val < l + j.val
        omega
      exact .inr ⟨_,_,earlier,Fin.castSucc_lt_last _,A,B,z,fresh,
        (first i).trans hi,(second j).trans hj,last⟩
    | cast u =>
      induction u using Fin.addCases with
      | left s =>
        exact (hL s).reindex (fun v => (v.castAdd r).castSucc) (fun _ _ h => h) first
      | right s =>
        exact (hR s).reindex (fun v => (v.natAdd l).castSucc)
          (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr ((Fin.natAdd_lt_natAdd_iff l).mpr h))
          second

/-- The flattened proof uses the original syntax and number of nodes. -/
theorem LiteralTree.refutation (t : LiteralTree G S ∅ n k) :
    ∃ π : Refutation G k, ∀ i, LiteralLine G π.line i := by
  obtain ⟨line,hline,hroot⟩ := t.flatten
  refine ⟨⟨line,?_,hroot⟩,hline⟩
  intro i
  rcases hline i with h | ⟨j,l,hj,hl,A,B,z,_,h₁,h₂,h₃⟩
  · exact .inl h
  · exact .inr (.inr ⟨j,l,hj.trans hl,hl,A,B,{z},h₁,h₂,h₃⟩)

/-- Singleton resolution alone suffices in at most `2^(n+1) - 1` lines. -/
theorem Search.literal_refutation (h : Search G ∅ a n) :
    ∃ k ≤ 2^(n+1) - 1, ∃ π : Refutation G k, ∀ i, LiteralLine G π.line i := by
  obtain ⟨k,hk,t⟩ := h.literalTree
  exact ⟨k,hk,t.refutation⟩

/-- In particular this meets the bound allowing one weakening per leaf. -/
theorem Search.refutation (h : Search G ∅ a n) :
    ∃ k ≤ 3 * 2^n - 1, Nonempty (Refutation G k) := by
  obtain ⟨k,hk,π,_⟩ := h.literal_refutation
  rw [pow_succ] at hk
  exact ⟨k,by omega,⟨π⟩⟩

end BinaryRamsey.Branch
