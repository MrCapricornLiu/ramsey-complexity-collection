module
public import Ramsey.Local.Model

@[expose] public section

/-! # Short refutations from a cover by local polynomials

A nonzero local test certifies a violation on a fixed pair of positions.
Splitting on the two vertex names identifies a single violated input.
The two values of the selector share the same decision tree.
-/

noncomputable section
open scoped Classical
open MvPolynomial BinaryRamsey
namespace Ramsey.Local

section Derivations

variable {σ F : Type} [Field F] {a n k : ℕ} {A : Set (MvPolynomial σ F)}
  {C D E : Finset (MvPolynomial σ F)}

/-- The bound and rule fields of a semantic proof, before specifying its root. -/
private def ValidAt (A : Set (MvPolynomial σ F)) (a : ℕ)
    (line : Fin n → Finset (MvPolynomial σ F)) (i : Fin n) : Prop :=
  (∀ p ∈ line i, p.totalDegree ≤ a) ∧
  ((∃ p ∈ A, ∀ x, falsifies (line i) x → booleanEval p x = 1) ∨
    ∃ j k, j < i ∧ k < i ∧ ∀ x, falsifies (line i) x →
      falsifies (line j) x ∨ falsifies (line k) x)

private def Derives (A : Set (MvPolynomial σ F)) (a n : ℕ)
    (C : Finset (MvPolynomial σ F)) : Prop :=
  ∃ line : Fin n → Finset (MvPolynomial σ F), (∀ i, ValidAt A a line i) ∧
    ∃ i, line i = C

private theorem ValidAt.reindex {line : Fin n → Finset (MvPolynomial σ F)}
    {line' : Fin k → Finset (MvPolynomial σ F)} {i : Fin n}
    (h : ValidAt A a line i) (e : Fin n → Fin k) (he : StrictMono e)
    (hl : ∀ j, line' (e j) = line j) : ValidAt A a line' (e i) := by
  unfold ValidAt
  rw [hl]
  refine ⟨h.1,?_⟩
  rcases h.2 with h₀ | ⟨j,l,hj,hl',h'⟩
  · exact .inl h₀
  · exact .inr ⟨e j,e l,he hj,he hl',by rw [hl,hl]; exact h'⟩

private theorem initial (hd : ∀ p ∈ C, p.totalDegree ≤ a)
    (h : ∃ p ∈ A, ∀ x, falsifies C x → booleanEval p x = 1) :
    Derives A a 1 C :=
  ⟨fun _ => C,fun _ => ⟨hd,.inl h⟩,0,rfl⟩

/-- Concatenate the two premise derivations and append one inference. -/
private theorem join (hD : Derives A a n D) (hE : Derives A a k E)
    (hd : ∀ p ∈ C, p.totalDegree ≤ a)
    (h : ∀ x, falsifies C x → falsifies D x ∨ falsifies E x) :
    Derives A a (n+k+1) C := by
  obtain ⟨L,hL,i,hi⟩ := hD
  obtain ⟨R,hR,j,hj⟩ := hE
  let line : Fin (n+k+1) → Finset (MvPolynomial σ F) :=
    Fin.snoc (α := fun _ => Finset (MvPolynomial σ F)) (Fin.append L R) C
  have l (t : Fin n) : line (Fin.castAdd k t).castSucc = L t := by
    simp only [line,Fin.snoc_castSucc,Fin.append_left]
  have r (t : Fin k) : line (Fin.natAdd n t).castSucc = R t := by
    simp only [line,Fin.snoc_castSucc,Fin.append_right]
  have last : line (Fin.last (n+k)) = C := Fin.snoc_last _ _
  refine ⟨line,?_,Fin.last _,last⟩
  intro t
  induction t using Fin.lastCases with
  | last =>
    unfold ValidAt
    rw [last]
    refine ⟨hd,.inr ⟨_,_,Fin.castSucc_lt_last (i.castAdd k),
      Fin.castSucc_lt_last (j.natAdd n),?_⟩⟩
    rw [(l i).trans hi,(r j).trans hj]
    exact h
  | cast t =>
    induction t using Fin.addCases with
    | left s =>
      exact (hL s).reindex (fun u => (Fin.castAdd k u).castSucc) (fun _ _ h => h) l
    | right s =>
      exact (hR s).reindex (fun u => (Fin.natAdd n u).castSucc)
        (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr ((Fin.natAdd_lt_natAdd_iff n).mpr h)) r

/-- For each setting of U, one input is violated by all falsifiers of C
with that setting. The full tree uses one line per leaf and internal node. -/
private theorem split_on (ha : 1 ≤ a) (U : Finset σ) (C : Finset (MvPolynomial σ F))
    (hd : ∀ p ∈ C, p.totalDegree ≤ a)
    (h : ∀ x : σ → Bool, ∃ p ∈ A, ∀ y, falsifies C y →
      (∀ z ∈ U, x z = y z) → booleanEval p y = 1) :
    ∃ n, n+1 = 2^U.card * 2 ∧ Derives A a n C := by
  induction U using Finset.induction_on generalizing C with
  | empty =>
    obtain ⟨p,hp,h'⟩ := h (fun _ => false)
    exact ⟨1,by simp,initial hd ⟨p,hp,fun y hy => h' y hy (by simp)⟩⟩
  | insert z U hz ih =>
    let B (b : Bool) : MvPolynomial σ F := if b then X z else 1-X z
    have he (b : Bool) (x : σ → Bool) :
        falsifies (insert (B b) C) x ↔ x z = b ∧ falsifies C x := by
      have hb : booleanEval (B b) x ≠ 0 ↔ x z = b := by
        cases b <;> cases hx : x z <;> simp [B,booleanEval,hx]
      rw [falsifies,Finset.forall_mem_insert,hb]
      rfl
    have branch (b : Bool) :
        ∃ n, n+1 = 2^U.card * 2 ∧ Derives A a n (insert (B b) C) := by
      apply ih
      · rw [Finset.forall_mem_insert]
        refine ⟨le_trans ?_ ha,hd⟩
        cases b
        · exact (totalDegree_sub _ _).trans (by simp)
        · simp [B]
      · intro x
        obtain ⟨p,hp,h'⟩ := h (Function.update x z b)
        refine ⟨p,hp,fun y hy hxy => ?_⟩
        rw [he] at hy
        apply h' y hy.2
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (Function.update_self _ _ _).trans hy.1.symm
        · have hwz : w ≠ z := fun hwz => hz (hwz ▸ hw)
          rw [Function.update_of_ne hwz]
          exact hxy w hw
    obtain ⟨p,hp,h₀⟩ := branch false
    obtain ⟨q,hq,h₁⟩ := branch true
    refine ⟨_,?_,join h₀ h₁ hd ?_⟩
    · rw [Finset.card_insert_of_notMem hz,pow_succ]
      omega
    · intro x hx
      rw [he,he]
      cases x z <;> simp [hx]

/-- Eliminate the local tests one by one. The base case is a tautology
obtained by weakening any input. -/
private theorem eliminate {ι : Type} (hA : A.Nonempty) (Q : ι → MvPolynomial σ F)
    (hd : ∀ i, (Q i).totalDegree ≤ a)
    (hQ : ∀ i, ∃ n, n+1 = k ∧ Derives A a n {Q i})
    (U : Finset ι) (C : Finset (MvPolynomial σ F))
    (hC : ∀ p ∈ C, p.totalDegree ≤ a)
    (hc : ∀ x, falsifies C x → ∃ i ∈ U, booleanEval (Q i) x = 1) :
    ∃ n, n = U.card * k + 1 ∧ Derives A a n C := by
  induction U using Finset.induction_on generalizing C with
  | empty =>
    obtain ⟨p,hp⟩ := hA
    refine ⟨1,by simp,initial hC ⟨p,hp,fun x hx => ?_⟩⟩
    obtain ⟨i,hi,_⟩ := hc x hx
    exact False.elim (Finset.notMem_empty i hi)
  | insert i U hi ih =>
    have he (x : σ → Bool) :
        falsifies (insert (1-Q i) C) x ↔ booleanEval (Q i) x ≠ 1 ∧ falsifies C x := by
      have hi' : booleanEval (1-Q i) x ≠ 0 ↔ booleanEval (Q i) x ≠ 1 := by
        rw [show booleanEval (1-Q i) x = 1-booleanEval (Q i) x by simp [booleanEval],
          ne_eq,sub_eq_zero,eq_comm]
      rw [falsifies,Finset.forall_mem_insert,hi']
      rfl
    have hd' : ∀ p ∈ insert (1-Q i) C, p.totalDegree ≤ a := by
      rw [Finset.forall_mem_insert]
      exact ⟨(totalDegree_sub _ _).trans (max_le (by simp) (hd i)),hC⟩
    have hc' : ∀ x, falsifies (insert (1-Q i) C) x →
        ∃ j ∈ U, booleanEval (Q j) x = 1 := by
      intro x hx
      rw [he] at hx
      obtain ⟨j,hj,hj'⟩ := hc x hx.2
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact False.elim (hx.1 hj')
      · exact ⟨j,hj,hj'⟩
    obtain ⟨p,hp,h₀⟩ := ih _ hd' hc'
    obtain ⟨q,hq,h₁⟩ := hQ i
    refine ⟨_,?_,join h₀ h₁ hC ?_⟩
    · rw [Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul]
      omega
    · intro x hx
      by_cases hi' : booleanEval (Q i) x = 1
      · exact .inr (by simp [falsifies,hi'])
      · exact .inl ((he x).mpr ⟨hi',hx⟩)

end Derivations

variable {m d : ℕ} {g : RG m}

private theorem piece_or_zero (h : Pieces g d) (z : Point m) (c : Bool) :
    ∃ P : MvPolynomial (Pair m) (ZMod 2), P.totalDegree ≤ d ∧
      (Bad g c z → booleanEval P z = 1) ∧
      (∀ w, booleanEval P w = 1 → Bad g c w) := by
  by_cases hz : Bad g c z
  · obtain ⟨P,hd,hz',hs⟩ := h c z hz
    exact ⟨P,hd,fun _ => hz',hs⟩
  · exact ⟨0,by simp,fun h' => False.elim (hz h'),by simp [booleanEval]⟩

/-- One equation for each original clause. Its falsity set contains the
falsifiers of that clause and only violations on the same position pair.
The selector is handled by interpolation, so the tree branches on 2m bits. -/
private theorem clause_piece (h : Pieces g d) (z : ClauseIndex m) :
    ∃ Q : MvPolynomial (Variable m) (ZMod 2), Q.totalDegree ≤ d+1 ∧
      (∃ n, n+1 = 2^(2*m+1) ∧ Derives (ramseyInputs (Positions m) (ZMod 2) g) (d+1) n {Q}) ∧
      (∀ a, ¬Sat a (clause (simple g) z.1.val.1 z.1.val.2 z.2.1 z.2.2) →
        booleanEval Q a = 1) := by
  rcases z with ⟨⟨⟨i,j⟩,hij⟩,x,y⟩
  change i < j at hij
  let u : Point m := Sum.elim x y
  let ρ : Pair m → Variable m := Sum.elim (fun b => some (i,b)) (fun b => some (j,b))
  choose P hd hp hs using piece_or_zero h u
  let Q := rename ρ (P false) * (1-X none) + rename ρ (P true) * X none
  have hQ : Q.totalDegree ≤ d+1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_rename_le _ _).trans (hd false))
        ((totalDegree_sub _ _).trans (by simp)))
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_rename_le _ _).trans (hd true)) (by simp))
  have he (a : Assignment m) : booleanEval Q a = booleanEval (P (a none)) (a ∘ ρ) := by
    cases ha : a none <;> simp [Q,booleanEval,eval_rename,ha,Function.comp_def]
  refine ⟨Q,hQ,?_,?_⟩
  · have hρ : Function.Injective ρ := by
      rintro (b|b) (c|c) <;> simp [ρ,hij.ne,hij.ne.symm]
    let U := Finset.univ.image ρ
    have hU : U.card = 2*m := by
      rw [show U = Finset.univ.image ρ from rfl,Finset.card_image_of_injective _ hρ]
      simp [Pair,two_mul]
    have hleaf (a : Assignment m) : ∃ p ∈ ramseyInputs (Positions m) (ZMod 2) g,
        ∀ b, falsifies {Q} b → (∀ z ∈ U, a z = b z) → booleanEval p b = 1 := by
      refine ⟨ramseyInput g i j (left (a ∘ ρ)) (right (a ∘ ρ)),⟨_,_,hij.ne,_,_,rfl⟩,?_⟩
      intro b hb hab
      have heq : a ∘ ρ = b ∘ ρ :=
        funext fun t => hab _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      have hn := hb Q (Finset.mem_singleton_self _)
      rw [he] at hn
      rw [heq,booleanEval_ramseyInput,ite_eq_left]
      exact ⟨rfl,rfl,hs _ _ ((show ∀ v : ZMod 2, v ≠ 0 → v = 1 by decide) _ hn)⟩
    obtain ⟨n,hn,hD⟩ := split_on (a:=d+1) (by omega) U {Q} (by simpa using hQ) hleaf
    exact ⟨n,by rw [hn,hU,pow_succ],hD⟩
  · intro a ha
    obtain ⟨hx,hy,hc⟩ := (sat_clause g a i j x y).mp ha
    have heq : a ∘ ρ = u := by
      funext b
      cases b with
      | inl t => exact congrFun hx t
      | inr t => exact congrFun hy t
    rw [he,heq]
    exact hp _ hc

/-- Exact length of the constructed refutation. Each local tree has
2^(2m+1) − 1 lines, and one inference eliminates its test. -/
theorem Pieces.short_exact (h : Pieces g d) (hu : Unsat (simple g)) :
    Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) (d+1)
      (Fintype.card (ClauseIndex m) * 2^(2*m+1) + 1)) := by
  choose Q hd hQ hs using clause_piece h
  have hc (a : Assignment m) : ∃ z ∈ Finset.univ, booleanEval (Q z) a = 1 := by
    have hv : ∃ C, IsInput (simple g) C ∧ ¬Sat a C := by
      by_contra! h'
      exact hu ⟨a,h'⟩
    obtain ⟨_,⟨i,j,hij,x,y,rfl⟩,ha⟩ := hv
    let z : ClauseIndex m := (⟨(i,j),hij⟩,x,y)
    exact ⟨z,Finset.mem_univ _,hs z a ha⟩
  have hA : (ramseyInputs (Positions m) (ZMod 2) g).Nonempty := by
    obtain ⟨z,_,_⟩ := hc (fun _ => false)
    exact ⟨_,_,_,z.1.property.ne,z.2.1,z.2.2,rfl⟩
  obtain ⟨n,hn,L,hL,i,hi⟩ := eliminate hA Q hd hQ Finset.univ ∅ (by simp) (fun a _ => hc a)
  rw [Finset.card_univ] at hn
  rw [← hn]
  exact ⟨⟨L,fun j => (hL j).1,fun j => (hL j).2,i,by simp [hi,falsifies]⟩⟩

theorem Pieces.short_count (h : Pieces g d) (hu : Unsat (simple g)) :
    ∃ n ≤ Fintype.card (ClauseIndex m) * 2^(2*m+1) + 1,
      Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) (d+1) n) :=
  ⟨_,le_rfl,h.short_exact hu⟩

/-- A polynomial bound in m and the vertex count 2^m. -/
theorem Pieces.short (h : Pieces g d) (hu : Unsat (simple g)) :
    ∃ n ≤ 2 * (3*m)^2 * (2^m)^4 + 1,
      Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) (d+1) n) := by
  obtain ⟨n,hn,hπ⟩ := h.short_count hu
  refine ⟨n,hn.trans ?_,hπ⟩
  apply Nat.add_le_add_right
  refine (Nat.mul_le_mul_right _ (clause_index_bound m)).trans ?_
  rw [pow_succ 2 (2*m),Nat.mul_comm 2 m,pow_mul]
  exact le_of_eq (by ring)

end Ramsey.Local
