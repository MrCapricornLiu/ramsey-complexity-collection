module
public import Ramsey.Prune.Finite

/-! # From overlapping semantic trees to query trees and expansion of a DAG -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open BinaryRamsey Local CellTree
open Parity (K)

variable {σ : Type} {d l n m t : ℕ} {A : Set (Query σ)}
    {C : Line σ K} {G : SimpleGraph (Vert m)} {g : RG m}

theorem to_branch (h : ClauseTree A d C l) :
    ∃ k, 2*k = l+1 ∧ Branch A d C k := by
  induction h with
  | leaf hb hp hs => exact ⟨1,rfl,.leaf hb hp hs⟩
  | fork hb _ _ hc _ ih₁ ih₂ =>
    obtain ⟨a,ha,h₁⟩ := ih₁
    obtain ⟨b,hb',h₂⟩ := ih₂
    exact ⟨a+b,by omega,.join hb h₁ h₂ (fun x => (hc x).mp)⟩

def Steps (π : ResPC A d n) (D : Fin n → ℕ) :=
  ∀ i, (∃ P ∈ A, ∀ x, falsifies (π.line i) x → booleanEval P x = 1) ∨
    ∃ j k, j < i ∧ k < i ∧ D j < D i ∧ D k < D i ∧
      ∀ x, falsifies (π.line i) x → falsifies (π.line j) x ∨ falsifies (π.line k) x

theorem unravel (π : ResPC A d n) (D : Fin n → ℕ) (hd : Steps π D) (i : Fin n) :
    ∃ k ≤ 2^(D i), Branch A d (π.line i) k := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hd i with ⟨P,hp,h⟩|⟨j,k,hj,hk,dj,dk,h⟩
    · exact ⟨1,Nat.one_le_two_pow,.leaf (π.bound i) hp h⟩
    obtain ⟨a,ha,h₁⟩ := ih j hj
    obtain ⟨b,hb,h₂⟩ := ih k hk
    refine ⟨a+b,?_,.join (π.bound i) h₁ h₂ h⟩
    have h₃ := (Nat.mul_le_mul_left 2 ha).trans (by
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) dj : 2 * _ ≤ 2^(D i))
    have h₄ := (Nat.mul_le_mul_left 2 hb).trans (by
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) dk : 2 * _ ≤ 2^(D i))
    omega

theorem sound_inputs (u : Equiv.Perm (Vert m)) (hg : simple g = reindex u G) :
    ∀ P ∈ ramseyInputs (Positions m) K g, Sound G (fun _ => u) P := by
  rintro _ ⟨i,j,hij,x,y,rfl⟩
  by_cases he : G.Adj (u x) (u y)
  · have hb : edge g x y = true := by rw [← simple_adj,hg]; exact he
    have hn : x ≠ y := by rintro rfl; exact G.loopless.irrefl _ he
    obtain ⟨i',j',h'⟩ : ∃ i' j' : Position m, i' < j' :=
      (lt_or_gt_of_ne hij).elim (fun h => ⟨_,_,h⟩) (fun h => ⟨_,_,h⟩)
    refine ⟨i',j',h',x,x,G.loopless.irrefl _,?_⟩
    intro X hx hp
    simp [booleanEval_ramseyInput,hn,hb,hx] at hp
  have hit (X : Assignment m) (h : booleanEval (ramseyInput (F:=K) g i j x y) X = 1) :
      atName i X = x ∧ atName j X = y := by
    rw [booleanEval_ramseyInput] at h
    split_ifs at h with he
    · exact ⟨he.1,he.2.1⟩
    contradiction
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact ⟨i,j,hl,x,y,he,fun X _ hp => hit X hp⟩
  exact ⟨j,i,hl,y,x,fun h => he h.symm,fun X _ hp => (hit X hp).symm⟩

theorem partition (h : Difficult G d t) (u : Equiv.Perm (Vert m))
    (hg : simple g = reindex u G) (l : ℕ)
    (hπ : ClauseTree (ramseyInputs (Positions m) K g) d ∅ l) : 2 * 2^(3*t^2) ≤ l+1 := by
  obtain ⟨k,hk,hb⟩ := to_branch hπ
  have := h _ _ (sound_inputs u hg) _ k hb (by simp [falsifies])
  omega

theorem query (h : Difficult G d t) (u : Equiv.Perm (Vert m)) (hg : simple g = reindex u G)
    (l : ℕ) (hπ : Tree (ramseyInputs (Positions m) K g) d Set.univ l) : 2^(3*t^2) ≤ l := by
  obtain ⟨k,hk,hk'⟩ := hπ.clauseTree
  have := partition h u hg k hk'
  omega

theorem depth (h : Difficult G d t) (u : Equiv.Perm (Vert m)) (hg : simple g = reindex u G)
    (π : ResPC (ramseyInputs (Positions m) K g) d n) (D : Fin n → ℕ) (hd : Steps π D)
    (i : Fin n) (hr : ∀ x, falsifies (π.line i) x) : 3*t^2 ≤ D i := by
  obtain ⟨k,hk,hb⟩ := unravel π D hd i
  have hh := (h _ _ (sound_inputs u hg) _ _ hb hr).trans hk
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

end Ramsey.Prune
