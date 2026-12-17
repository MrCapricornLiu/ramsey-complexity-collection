module
public import Ramsey.Local.Model

@[expose] public section

/-! # Deleting a group of equations with one shared premise

A prefix is a derivation without the requirement to end in a contradiction.
A segment can use an earlier line many times and appends only its new nodes.
All rules are the ones in ResPC, including its single-input rule.
-/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey.Local

abbrev Line (σ F : Type) [Field F] := Finset (MvPolynomial σ F)

variable {σ F : Type} [Field F] {A : Set (MvPolynomial σ F)} {a n k : ℕ}
    {B C D E : Line σ F}

def Bound (a : ℕ) (C : Line σ F) : Prop := ∀ P ∈ C, P.totalDegree ≤ a

structure Prefix (A : Set (MvPolynomial σ F)) (a n : ℕ) where
  line : Fin n → Line σ F
  bound : ∀ i, Bound a (line i)
  rule : ∀ i, (∃ p ∈ A, ∀ x, falsifies (line i) x → booleanEval p x = 1) ∨
    ∃ j k, j < i ∧ k < i ∧ ∀ x, falsifies (line i) x →
      falsifies (line j) x ∨ falsifies (line k) x

namespace Prefix

def Has (L : Prefix A a n) (C : Line σ F) : Prop := ∃ i, L.line i = C

def Extends (L : Prefix A a n) (R : Prefix A a k) : Prop :=
  ∀ C, Has L C → Has R C

theorem Extends.trans {l : ℕ} {L : Prefix A a n} {R : Prefix A a k} {T : Prefix A a l}
    (h : L.Extends R) (h' : R.Extends T) : L.Extends T :=
  fun C hc => h' C (h C hc)

def Append (L : Prefix A a n) (C : Line σ F) (k : ℕ) : Prop :=
  ∃ R : Prefix A a (n+k), L.Extends R ∧ R.Has C

theorem push (L : Prefix A a n) (hC : Bound a C)
    (h : (∃ p ∈ A, ∀ x, falsifies C x → booleanEval p x = 1) ∨
     ∃ D E, L.Has D ∧ L.Has E ∧ ∀ x, falsifies C x → falsifies D x ∨ falsifies E x) :
    L.Append C 1 := by
  let line : Fin (n+1) → Line σ F := Fin.snoc (α := fun _ => Line σ F) L.line C
  have old (i : Fin n) : line i.castSucc = L.line i := by simp [line]
  have new : line (Fin.last n) = C := Fin.snoc_last _ _
  have hd (i) : Bound a (line i) := by
    induction i using Fin.lastCases with
    | last => rwa [new]
    | cast i => rw [old]; exact L.bound i
  suffices ∃ R : Prefix A a (n+1), R.line = line by
    obtain ⟨R,hR⟩ := this
    refine ⟨R,?_,Fin.last _,by rw [hR,new]⟩
    rintro D ⟨i,rfl⟩
    exact ⟨i.castSucc,by rw [hR,old]⟩
  refine ⟨⟨line,hd,?_⟩,rfl⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [new]
    rcases h with hi | ⟨D,E,⟨j,rfl⟩,⟨k,rfl⟩,h⟩
    · exact .inl hi
    · exact .inr ⟨_,_,Fin.castSucc_lt_last j,Fin.castSucc_lt_last k,by rw [old,old]; exact h⟩
  | cast i =>
    rw [old]
    rcases L.rule i with hi | ⟨j,k,hj,hk,h⟩
    · exact .inl hi
    · exact .inr ⟨j.castSucc,k.castSucc,hj,hk,by rw [old,old]; exact h⟩

/-- A leaf costs an ordinary input clause and one inference using B. -/
private theorem leaf {W : ℕ} (ha : 1 ≤ a) (L : Prefix A a n) (hb : L.Has B)
    (hC : Bound a C) {p : MvPolynomial σ F} (hp : p ∈ A) (h : BitClause p W)
    (hs : ∀ x, falsifies C x → falsifies B x ∨ booleanEval p x = 1) :
    L.Append C 2 := by
  obtain ⟨U,_,hd,hu,he⟩ := h
  let E := U.image (fun l => 1-l)
  have he' (x : σ → Bool) : falsifies E x ↔ booleanEval p x = 1 := by
    rw [he,falsifies]
    unfold E
    rw [Finset.forall_mem_image]
    refine forall_congr' fun l => forall_congr' fun hl => ?_
    rw [show booleanEval (1-l) x = 1-booleanEval l x by simp [booleanEval]]
    rcases hu l hl x with h|h <;> simp [h]
  have hd' : Bound a E := by
    intro q hq
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hq
    exact (totalDegree_sub _ _).trans ((max_le (by simp) (hd _ hl)).trans ha)
  obtain ⟨L',hl',he''⟩ := L.push hd' (.inl ⟨p,hp,fun x => (he' x).mp⟩)
  obtain ⟨R,hr,hr'⟩ := L'.push hC (.inr ⟨B,E,hl' B hb,he'',
    fun x hx => (hs x hx).imp_right (he' x).mpr⟩)
  exact ⟨R,hl'.trans hr,hr'⟩

/-- Split on U. Reusing B in each of the leaves costs no copies of B. -/
theorem split {W : ℕ} (ha : 1 ≤ a) (hw : ∀ p ∈ A, BitClause p W)
    (L : Prefix A a n) (hb : L.Has B) (U : Finset σ) (hC : Bound a C)
    (h : ∀ y : σ → Bool, ∃ p ∈ A, ∀ x, falsifies C x →
      (∀ z ∈ U, y z = x z) → falsifies B x ∨ booleanEval p x = 1) :
    ∃ t, t+1 = 3*2^U.card ∧ L.Append C t := by
  induction U using Finset.induction_on generalizing n C with
  | empty =>
    obtain ⟨p,hp,h'⟩ := h (fun _ => false)
    exact ⟨2,by simp,leaf ha L hb hC hp (hw p hp) (fun x hx => h' x hx (by simp))⟩
  | insert z U hz ih =>
    let f (b : Bool) : MvPolynomial σ F := if b then X z else 1-X z
    have he (b : Bool) (x : σ → Bool) :
        falsifies (insert (f b) C) x ↔ x z = b ∧ falsifies C x := by
      have hg : booleanEval (f b) x ≠ 0 ↔ x z = b := by
        cases b <;> cases hx : x z <;> simp [f,booleanEval,hx]
      rw [falsifies,Finset.forall_mem_insert,hg]
      rfl
    have branch {l : ℕ} (L' : Prefix A a l) (hb' : L'.Has B) (b : Bool) :
        ∃ t, t+1 = 3*2^U.card ∧ L'.Append (insert (f b) C) t := by
      apply ih L' hb'
      · unfold Bound
        rw [Finset.forall_mem_insert]
        refine ⟨le_trans ?_ ha,hC⟩
        cases b
        · exact (totalDegree_sub _ _).trans (by simp)
        · simp [f]
      · intro y
        obtain ⟨p,hp,h'⟩ := h (Function.update y z b)
        refine ⟨p,hp,fun x hx hy => ?_⟩
        rw [he] at hx
        apply h' x hx.2
        intro w hw'
        rcases Finset.mem_insert.mp hw' with rfl|hw'
        · rw [Function.update_self,hx.1]
        · rw [Function.update_of_ne (show w ≠ z by rintro rfl; contradiction)]
          exact hy w hw'
    obtain ⟨l,hl,L₁,h₁,h₁'⟩ := branch L hb false
    obtain ⟨r,hr,L₂,h₂,h₂'⟩ := branch L₁ (h₁ B hb) true
    obtain ⟨R,hR,hR'⟩ := L₂.push hC (.inr ⟨_,_,h₂ _ h₁',h₂',by
      intro x hx
      rw [he,he]
      cases x z <;> simp [hx]⟩)
    refine ⟨l+r+1,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hz,pow_succ]
      omega
    · unfold Append
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact ⟨R,(h₁.trans h₂).trans hR,hR'⟩

end Prefix
end Ramsey.Local
