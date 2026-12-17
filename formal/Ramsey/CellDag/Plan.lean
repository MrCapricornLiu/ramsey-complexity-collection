module
public import Ramsey.CellDag.BatchGoal
public import Ramsey.CellTree.Inside

/-! # Composing derivations with a shared prefix -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey Local
open Parity (K V Func)

variable {m n n' k l : ℕ} {g : RG m} {L : Rows g n}
    {S T U : Set (Assignment m)}

def Closed (S : Set (Assignment m)) :=
  ∀ x ∉ S, ∃ f ∈ V (Variable m) (degree m), f x = 0 ∧ ∀ y ∈ S, f y = 1

theorem Closed.realize (h : Closed S) :
    ∃ D : Line (Variable m) K, Bound (degree m) D ∧ ∀ x, falsifies D x ↔ x ∈ S := by
  have hx (x : {x // x ∉ S}) : ∃ P : Query (Variable m), P.totalDegree ≤ degree m ∧
      booleanEval P x.val = 0 ∧ ∀ y ∈ S, booleanEval P y = 1 := by
    obtain ⟨f,hf,hx,h⟩ := h x.val x.property
    obtain ⟨p,hp,rfl⟩ := Parity.V_rep hf
    exact ⟨p,hp,hx,h⟩
  choose p hd hz hone using hx
  refine ⟨univ.image p,?_,fun x => ⟨?_,?_⟩⟩
  · intro P hP
    obtain ⟨z,_,rfl⟩ := mem_image.mp hP
    exact hd z
  · intro H
    by_contra neg
    let z : {x // x ∉ S} := ⟨x,neg⟩
    exact H (p z) (mem_image_of_mem _ (mem_univ z)) (hz z)
  intro hx P hP
  obtain ⟨z,_,rfl⟩ := mem_image.mp hP
  rw [hone z x hx]
  exact one_ne_zero

def Solve (L : Rows g n) (S : Set (Assignment m)) (k : ℕ) : Prop :=
  ∀ ⦃p : ℕ⦄ (R : Rows g p), L.Extends R → ∃ q ≤ p+k, ∃ R' : Rows g q, R.Extends R' ∧ Stored R' S

theorem Stored.mono (h : Stored L T) (st : S ⊆ T) : Stored L S := by
  obtain ⟨D,hD,h⟩ := h
  exact ⟨D,hD,fun x hx => h _ (st hx)⟩

theorem Stored.later (h : Stored L S) {R : Rows g n'} (hr : L.Extends R) : Stored R S := by
  obtain ⟨D,hD,h⟩ := h
  exact ⟨D,hr D hD,h⟩

theorem Stored.free (h : Stored L S) : Solve L S 0 :=
  fun _ R hr => ⟨_,le_rfl,R,fun _ a => a,h.later hr⟩

theorem Solve.sub (h : Solve L T k) (hs : S ⊆ T) : Solve L S k := by
  intro p R hr
  obtain ⟨q,hq,X,hx,hs'⟩ := h R hr
  exact ⟨q,hq,X,hx,hs'.mono hs⟩

theorem Solve.more (h : Solve L S k) (hk : k ≤ l) : Solve L S l := by
  intro p R hr
  obtain ⟨q,hq,hs⟩ := h R hr
  exact ⟨q,hq.trans (Nat.add_le_add_left hk p),hs⟩

theorem Solve.join (h : Closed S) (a : Solve L T k) (b : Solve L U l)
    (cover : ∀ x ∈ S, x ∈ T ∨ x ∈ U) :
    Solve L S (k+l+1) := by
  intro p R hr
  obtain ⟨q,hq,Q,hQ,D,hd,ha⟩ := a R hr
  obtain ⟨t,ht,W,hW,E,he,hb⟩ := b Q (hr.trans hQ)
  obtain ⟨C,hc,hc'⟩ := h.realize
  obtain ⟨X,hX,hcX⟩ := W.push hc (.inr ⟨D,E,hW D hd,he,fun x hx =>
    (cover x ((hc' _).mp hx)).imp (ha x) (hb x)⟩)
  exact ⟨t+1,by omega,X,hQ.trans (hW.trans hX),C,hcX,fun x hx => (hc' x).mpr hx⟩

theorem Solve.finish (h : Solve L Set.univ k) : ∃ q ≤ n+k,
    Nonempty (ResPC (ramseyInputs (Positions m) K g) (degree m) q) := by
  obtain ⟨q,hq,R,_,D,⟨i,rfl⟩,hf⟩ := h L (fun _ a => a)
  exact ⟨q,hq,⟨⟨R.line,R.bound,R.rule,i,fun x => hf x (Set.mem_univ x)⟩⟩⟩

end Ramsey.CellDag
