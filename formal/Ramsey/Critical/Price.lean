module
public import Ramsey.Critical.Extract
public import Ramsey.Critical.Pair

/-! # Static characterization at full input degree -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}
open Parity (IsProduct)

variable {B T : Finset (Func σ)} {I : Space σ}

theorem covered (h : Tests T (span K (↑B : Set (Func σ)))) (x : Point σ) :
    ∃ f ∈ B, f x ≠ 0 := by
  obtain ⟨g,hg,hx⟩ := h.2 x
  by_contra! he
  apply hx
  refine Submodule.span_induction (p:=fun f _ => f x = 0)
    (fun f hf => he _ hf) rfl ?_ ?_ (h.1 _ hg)
  · exact fun _ _ _ _ hf hg => by simp [hf,hg]
  · exact fun _ _ _ hf => by simp [hf]

theorem buy [Fintype σ] (ha : (↑B : Set (Func σ)) ⊆ A)
    (hp : ∀ f ∈ B, IsProduct w f) (hT : Tests T (span K (↑B : Set (Func σ))))
    (hl : ∃ g ∈ T, ∀ f ∈ T, f ≠ g → f ∈ V σ w) :
    ∃ t ∈ Counts A w, t ≤ B.card + T.card/2 := by
  obtain ⟨g,hg,hl⟩ := hl
  obtain ⟨p,hp',_⟩ := covered hT (fun _ => false)
  obtain ⟨E,he,hE,h⟩ := pay (A:=A) hT hl hg
  have hd : Der A (span K (↑(B ∪ E) : Set (Func σ))) 1 := by
    refine h _ (fun _ hf => Der.of_span ha ⟨p,hp'⟩ ?_ hf) ?_
    · exact span_mono (show (↑B : Set (Func σ)) ⊆ ↑(B ∪ E) from
        fun _ h' => mem_union_left E h')
    exact fun f hf => subset_span (mem_union_right B hf)
  obtain ⟨t,ht,ht'⟩ := hd.to_counts (w:=w) (fun f hf =>
    (mem_union.mp hf).elim (hp f) (hE f))
  exact ⟨_,ht,ht'.trans ((card_union_le _ _).trans (Nat.add_le_add_left he _))⟩

theorem upper [Fintype σ] {s : ℕ} (ha : ∀ p ∈ A, p ∈ V σ w) (hs : s ∈ Prices A) :
    ∃ t ∈ Counts A w, t ≤ s := by
  obtain ⟨B,T,hB,hT,rfl⟩ := hs
  have hle : span K (↑B : Set (Func σ)) ≤ V σ w := span_le.mpr fun f hf => ha _ (hB hf)
  obtain ⟨D,hd,hc,he,_⟩ := exists_finset_span_eq_linearIndepOn K (↑B : Set (Func σ))
  have had : (↑D : Set (Func σ)) ⊆ A := hd.trans hB
  rw [← hc]
  refine buy (T:=T) had (fun f hf => single (ha _ (had hf))) ?_ ?_
  · rwa [he]
  obtain ⟨g,hg,_⟩ := hT.2 (fun _ => false)
  exact ⟨g,hg,fun f hf _ => hle (hT.1 f hf)⟩

theorem price : Goal := by
  intro σ _ A w
  refine ⟨fun _ => lower,fun ha => ⟨fun _ => upper ha,fun t => ?_⟩⟩
  constructor
  · intro h
    have hl {s} (hs : s ∈ Prices A) : t ≤ s := by
      obtain ⟨_,hh,he⟩ := upper ha hs
      exact (h.2 hh).trans he
    obtain ⟨s,hs,he⟩ := lower h.1
    exact ⟨le_antisymm he (hl hs) ▸ hs,fun _ hs => hl hs⟩
  intro h
  have hl {s} (hs : s ∈ Counts A w) : t ≤ s := by
    obtain ⟨_,hh,he⟩ := lower hs
    exact (h.2 hh).trans he
  obtain ⟨s,hs,he⟩ := upper ha h.1
  exact ⟨le_antisymm he (hl hs) ▸ hs,fun _ hs => hl hs⟩

/-- Link the generic strict rule to the original definition on a signed CNF. -/
theorem actual {ι : Type} (B : ι → Finset (σ × Bool)) :
    Raw (Core.inputs B) = Core.Actual B := by
  funext S
  apply propext
  constructor
  · rintro ⟨f,⟨i,rfl⟩,h⟩
    exact ⟨i,h⟩
  rintro ⟨i,h⟩
  exact ⟨_,⟨i,rfl⟩,h⟩

end Ramsey.Critical
