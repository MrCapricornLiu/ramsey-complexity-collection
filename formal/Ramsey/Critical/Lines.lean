module
public import Ramsey.Critical.Challenge

/-! # Binary semantic derivations over a fixed dictionary span

The induction is over two-premise inferences. The translation to lists
retains the dictionary, even when both subderivations are used repeatedly.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}

inductive Der (A : Set (Func σ)) (D : Space σ) : Func σ → Prop
  | input {f} (ha : f ∈ A) (hd : f ∈ D) : Der A D f
  | merge {f g h} (l : Der A D f) (r : Der A D g) (hd : h ∈ D)
      (sound : ∀ x, h x ≠ 0 → f x ≠ 0 ∨ g x ≠ 0) : Der A D h

namespace Der

variable {D E : Space σ} {f g : Func σ}

theorem mem (h : Der A D f) : f ∈ D := by
  cases h with
  | input _ hd => exact hd
  | merge _ _ hd _ => exact hd

theorem mono (h : Der A D f) (hle : D ≤ E) : Der A E f := by
  induction h with
  | input ha hd => exact .input ha (hle hd)
  | merge _ _ hd sound l r => exact .merge l r (hle hd) sound

theorem add (h : Der A D f) (h' : Der A D g) : Der A D (f+g) := by
  apply h.merge h' (D.add_mem h.mem h'.mem)
  intro x hx
  by_contra! hn
  exact hx (by simp [hn.1,hn.2])

theorem of_span {B : Set (Func σ)} (ha : B ⊆ A) (hne : B.Nonempty)
    (hd : span K B ≤ D) (hf : f ∈ span K B) : Der A D f := by
  have hz : Der A D 0 := by
    obtain ⟨p,hp⟩ := hne
    have h : Der A D p := .input (ha hp) (hd (subset_span hp))
    exact h.merge h D.zero_mem (fun _ hx => False.elim (hx rfl))
  refine Submodule.span_induction (p:=fun g _ => Der A D g)
    (fun _ h => .input (ha h) (hd (subset_span h))) hz ?_ ?_ hf
  · exact fun _ _ _ _ h h' => h.add h'
  · intro a f _ h
    rcases (show ∀ b : K, b = 0 ∨ b = 1 by decide) a with rfl | rfl
    · rwa [zero_smul]
    rwa [one_smul]

structure Chain (A : Set (Func σ)) (D : Space σ) (n : ℕ) where
  line : Fin n → Func σ
  mem : ∀ i, line i ∈ D
  rule : ∀ i, line i ∈ A ∨
    ∃ j k, j < i ∧ k < i ∧ ∀ x, line i x ≠ 0 → line j x ≠ 0 ∨ line k x ≠ 0

private theorem push (L : Chain A D n) (hd : f ∈ D)
    (h : f ∈ A ∨ ∃ g h : Func σ, g ∈ Set.range L.line ∧ h ∈ Set.range L.line ∧
      ∀ x, f x ≠ 0 → g x ≠ 0 ∨ h x ≠ 0) :
    ∃ m, ∃ R : Chain A D m, Set.range L.line ⊆ Set.range R.line ∧ f ∈ Set.range R.line := by
  let line : Fin (n+1) → Func σ := Fin.snoc (α:=fun _ => Func σ) L.line f
  have old (i : Fin n) : line i.castSucc = L.line i := by simp [line]
  have last : line (Fin.last n) = f := Fin.snoc_last _ _
  suffices ∃ R : Chain A D (n+1), R.line = line by
    obtain ⟨R,e⟩ := this
    refine ⟨_,R,?_,Fin.last _,by rw [e,last]⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc,by rw [e,old]⟩
  refine ⟨⟨line,?_,?_⟩,rfl⟩
  · intro i
    induction i using Fin.lastCases with
    | last => rwa [last]
    | cast i => rw [old]; exact L.mem i
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [last]
    rcases h with h | ⟨g,t,⟨j,rfl⟩,⟨k,rfl⟩,h⟩
    · exact .inl h
    exact .inr ⟨_,_,Fin.castSucc_lt_last j,Fin.castSucc_lt_last k,by rw [old,old]; exact h⟩
  | cast i =>
    rw [old]
    rcases L.rule i with h | ⟨j,k,hj,hk,h⟩
    · exact .inl h
    exact .inr ⟨j.castSucc,k.castSucc,hj,hk,by rw [old,old]; exact h⟩

theorem append (h : Der A D f) (L : Chain A D n) :
    ∃ m, ∃ R : Chain A D m, Set.range L.line ⊆ Set.range R.line ∧ f ∈ Set.range R.line := by
  induction h generalizing n with
  | input ha hd => exact push L hd (.inl ha)
  | merge _ _ hd sound left right =>
    obtain ⟨_,M,hm,hm'⟩ := left L
    obtain ⟨_,N,hn,hn'⟩ := right M
    obtain ⟨_,R,hr,hr'⟩ := push N hd (.inr ⟨_,_,hn hm',hn',sound⟩)
    exact ⟨_,R,hm.trans (hn.trans hr),hr'⟩

theorem to_counts [Fintype σ] {B : Finset (Func σ)}
    (h : Der A (span K (↑B : Set (Func σ))) 1)
    (hb : ∀ f ∈ B, Parity.IsProduct w f) : ∃ t ∈ Counts A w, t ≤ B.card := by
  have hs (j : Fin B.card) :
      ∃ P ≤ V σ w, Parity.zeroTest P = (B.equivFin.symm j).val := by
    obtain ⟨ι,S,p,hp,he⟩ := hb _ (B.equivFin.symm j).property
    rw [he]
    exact Parity.product_test S p hp
  choose P hp he using hs
  have hl : span K (↑B : Set (Func σ)) ≤
      span K (Set.range fun j => Parity.zeroTest (P j)) := by
    refine span_le.mpr fun f hf => subset_span ⟨B.equivFin ⟨f,hf⟩,?_⟩
    simp [he]
  obtain ⟨n,R,_,i,hi⟩ := h.append
    (show Chain A _ 0 from ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩)
  have hex : Nonempty (Parity.DepthFour (Raw A) w B.card n) := by
    refine ⟨⟨P,hp,R.line,fun i => hl (R.mem i),?_,i,hi⟩⟩
    intro j
    exact (R.rule j).imp (fun h => ⟨_,h,rfl⟩) id
  obtain ⟨π⟩ := hex
  obtain ⟨p,_,h⟩ := π.products
  exact ⟨_,⟨_,p,rfl⟩,h⟩

end Der
end Ramsey.Critical
