module
public import Ramsey.TreeChallenge
public import Ramsey.Completeness

@[expose] public section

/-! # Postorder traversal and size of a tree

The translation writes one line per occurrence, including every weakening.
The two premise intervals are disjoint even if the subderivations are equal.
The converse existence implication uses a fresh full decision tree rather
than unfolding a given DAG.
-/

noncomputable section
namespace BinaryRamsey.ParityTree

variable {m n k : ℕ} {G : SimpleGraph (Vertex m)} {C : Clause m}

/-- One check of the rule field, with no requirement about the root. -/
private def LineOK (G : SimpleGraph (Vertex m)) (line : Fin n → Clause m)
    (i : Fin n) : Prop :=
  IsInput G (line i) ∨
    (∃ j < i, ∀ a, Sat a (line j) → Sat a (line i)) ∨
    (∃ j k, j < i ∧ k < i ∧ ∃ (A B : Clause m) (f : Finset (Variable m)),
      line j = insert (f,false) A ∧ line k = insert (f,true) B ∧ line i = A ∪ B)

private theorem LineOK.move {line : Fin n → Clause m} {target : Fin k → Clause m}
    {i : Fin n} (ok : LineOK G line i) (e : Fin n → Fin k) (he : StrictMono e)
    (hl : ∀ j, target (e j) = line j) : LineOK G target (e i) := by
  unfold LineOK
  rw [hl]
  rcases ok with h | ⟨j,hj,hw⟩ | ⟨j,l,hj,hl',A,B,f,h₁,h₂,h₃⟩
  · exact .inl h
  · exact .inr (.inl ⟨e j, he hj, by rw [hl]; exact hw⟩)
  · exact .inr (.inr ⟨e j,e l,he hj,he hl',A,B,f,(hl j).trans h₁,(hl l).trans h₂,h₃⟩)

/-- The final index holds the specified root clause. -/
private theorem visit (tree : ParityTree G C n) :
    ∃ line : Fin n → Clause m, (∀ i, LineOK G line i) ∧
      ∃ j, j.val+1 = n ∧ line j = C := by
  induction tree with
  | @input C start =>
    exact ⟨fun _ => C,fun _ => .inl start,0,rfl,rfl⟩
  | @weaken C D n _ sound ih =>
    obtain ⟨L,hL,i,_,hi⟩ := ih
    let line : Fin (n+1) → Clause m := Fin.snoc (α := fun _ => Clause m) L D
    have prev (j : Fin n) : line j.castSucc = L j := Fin.snoc_castSucc _ _ _
    have last : line (Fin.last n) = D := Fin.snoc_last _ _
    refine ⟨line,?_,Fin.last n,rfl,last⟩
    intro t
    induction t using Fin.lastCases with
    | cast j => exact (hL j).move Fin.castSucc (fun _ _ h => h) prev
    | last =>
      refine .inr (.inl ⟨i.castSucc,Fin.castSucc_lt_last _,?_⟩)
      rw [prev,hi,last]
      exact sound
  | @resolve A B l r f _ _ hl hr =>
    obtain ⟨L,hL,i,_,hi⟩ := hl
    obtain ⟨R,hR,j,_,hj⟩ := hr
    let line : Fin (l+r+1) → Clause m :=
      Fin.snoc (α := fun _ => Clause m) (Fin.append L R) (A ∪ B)
    have left (u : Fin l) : line (u.castAdd r).castSucc = L u := by
      simp only [line, Fin.snoc_castSucc, Fin.append_left]
    have right (u : Fin r) : line (u.natAdd l).castSucc = R u := by
      simp only [line, Fin.snoc_castSucc, Fin.append_right]
    have last : line (Fin.last (l+r)) = A ∪ B := Fin.snoc_last _ _
    refine ⟨line,?_,Fin.last _,rfl,last⟩
    intro t
    induction t using Fin.lastCases with
    | last =>
      exact .inr (.inr ⟨_,_,Fin.castSucc_lt_last _,Fin.castSucc_lt_last _,A,B,f,
        (left i).trans hi,(right j).trans hj,last⟩)
    | cast t =>
      induction t using Fin.addCases with
      | left u =>
        exact (hL u).move (fun v => (v.castAdd r).castSucc) (fun _ _ h => h) left
      | right u =>
        exact (hR u).move (fun v => (v.natAdd l).castSucc)
          (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr ((Fin.natAdd_lt_natAdd_iff l).mpr h))
          right

theorem postorder (tree : ParityTree G ∅ n) :
    ∃ π : Refutation G n, ∃ j, j.val+1 = n ∧ π.line j = ∅ := by
  obtain ⟨line,hr,j,hj,h⟩ := visit tree
  exact ⟨⟨line,hr,j,h⟩,j,hj,h⟩

theorem sound (tree : ParityTree G ∅ n) : Unsat G :=
  tree.postorder.choose.unsat

private theorem leaf (hG : Unsat G) (C : Clause m)
    (h : ∀ a b, ¬Sat a C → ¬Sat b C → a = b) : ParityTree G C 2 := by
  have bad (a : Assignment m) : ∃ I, IsInput G I ∧ ¬Sat a I := by
    by_contra! ok
    exact hG ⟨a,ok⟩
  by_cases hx : ∃ a, ¬Sat a C
  · obtain ⟨a,ha⟩ := hx
    obtain ⟨I,hI,hi⟩ := bad a
    refine .weaken (.input hI) fun b hb => ?_
    by_contra hb'
    exact hi ((h b a hb' ha) ▸ hb)
  · obtain ⟨I,hI,_⟩ := bad (fun _ => false)
    exact .weaken (.input hI) fun a _ => by_contra fun ha => hx ⟨a,ha⟩

private theorem split (hG : Unsat G) (U : Finset (Variable m)) (C : Clause m)
    (h : ∀ a b, ¬Sat a C → ¬Sat b C → (∀ z ∈ U, a z = b z) → a = b) :
    ∃ n, n+1 = 3 * 2^U.card ∧ ParityTree G C n := by
  induction U using Finset.induction_on generalizing C with
  | empty =>
    exact ⟨2,by simp,leaf hG C (fun a b ha hb => h a b ha hb (by simp))⟩
  | insert z U hz ih =>
    have branch (v : Bool) :
        ∃ n, n+1 = 3 * 2^U.card ∧ ParityTree G (insert ({z},v) C) n := by
      apply ih
      intro a b ha hb hagree
      rw [sat_insert, holds_single, not_or] at ha hb
      apply h a b ha.2 hb.2
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | hmem
      · exact (by decide : ∀ x y w : Bool, x ≠ w → y ≠ w → x = y) _ _ _ ha.1 hb.1
      · exact hagree t hmem
    obtain ⟨p,hp,h₀⟩ := branch false
    obtain ⟨q,hq,h₁⟩ := branch true
    refine ⟨p+q+1,?_,by simpa only [Finset.union_self] using resolve {z} h₀ h₁⟩
    rw [Finset.card_insert_of_notMem hz, pow_succ, ← Nat.mul_assoc]
    omega

theorem upper : Upper := by
  intro m G hG
  obtain ⟨n,hn,h⟩ := split hG Finset.univ ∅
    (fun a b _ _ agree => funext fun z => agree z (Finset.mem_univ z))
  exact ⟨n, by simpa [Variable,Position] using hn, h⟩

theorem unsat_iff : Unsat G ↔ ∃ n, ParityTree G ∅ n :=
  ⟨fun h => (upper m G h).imp (fun _ hb => hb.2),fun ⟨_,tree⟩ => tree.sound⟩

end BinaryRamsey.ParityTree
