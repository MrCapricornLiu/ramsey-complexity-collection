module
public import Ramsey.Critical.Lines

/-! # Two tests per extra product

Keep one possibly high-degree test for the final pair. The inductive
hypothesis pays for all products needed to derive the remaining mask.
Each earlier pair pays only for its own mask.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}
open Parity (IsProduct one_V)

variable {I : Space σ} {q f g : Func σ}

theorem single (hf : f ∈ V σ w) : IsProduct w f :=
  ⟨Unit,{()},fun _ => f,fun _ _ => hf,by simp⟩

theorem with_factor (hq : IsProduct w q) (hf : f ∈ V σ w) : IsProduct w (q*f) := by
  obtain ⟨ι,S,p,hp,he⟩ := hq
  refine ⟨_,S.disjSum ({()} : Finset Unit),Sum.elim p (fun _ => f),?_,?_⟩
  · rintro (i|i) hi
    · exact hp i (by simpa using hi)
    exact hf
  rw [prod_disjSum,he]
  simp

/-- The theorem can be used in any dictionary containing I and the
specified extra products. The members of I themselves must be derivable. -/
def Pay (A : Set (Func σ)) (I : Space σ) (w k : ℕ) (q : Func σ) : Prop :=
  ∃ E : Finset (Func σ), E.card ≤ k ∧ (∀ f ∈ E, IsProduct w f) ∧
    ∀ D : Space σ, (∀ f ∈ I, Der A D f) → (∀ f ∈ E, f ∈ D) → Der A D q

theorem pay_one (hq : IsProduct w q) (hf : f ∈ I) (hg : g ∈ I)
    (hc : ∀ x, q x ≠ 0 → f x ≠ 0 ∨ g x ≠ 0) : Pay A I w 1 q := by
  refine ⟨{q},by simp,by simpa using hq,fun D h hd => ?_⟩
  exact (h f hf).merge (h g hg) (hd _ (mem_singleton_self _)) hc

theorem pay_next {t : Func σ} (hq : IsProduct w q) (hf : f ∈ I) (hg : g ∈ I)
    (ht : Pay A I w n t)
    (hc : ∀ x, (q-t) x ≠ 0 → f x ≠ 0 ∨ g x ≠ 0) : Pay A I w (n+1) q := by
  obtain ⟨E,he,hE,h⟩ := ht
  refine ⟨insert q E,(card_insert_le _ _).trans (by omega),
    by simpa [hq] using hE,fun D hi hd => ?_⟩
  rw [forall_mem_insert] at hd
  have h₁ := h D hi hd.2
  have h₂ := (hi f hf).merge (hi g hg) (D.sub_mem hd.1 h₁.mem) hc
  simpa only [sub_add_cancel] using h₂.add h₁

theorem take_test {T : Finset (Func σ)} (ht : 0 < T.card) :
    ∃ f ∈ T, ∃ R : Finset (Func σ), R ⊆ T ∧ R.card+1 = T.card ∧ T = insert f R := by
  obtain ⟨f,hf⟩ := card_pos.mp ht
  exact ⟨f,hf,T.erase f,erase_subset _ _,by rw [card_erase_of_mem hf]; omega,
    (insert_erase hf).symm⟩

theorem pairs {k : ℕ} {T : Finset (Func σ)} (hg : g ∈ I)
    (hi : ∀ f ∈ T, f ∈ I) (hl : ∀ f ∈ T, f ∈ V σ w)
    (hn : T.card = 2*k+1) (hq : IsProduct w q)
    (hc : ∀ x, q x ≠ 0 → g x ≠ 0 ∨ ∃ f ∈ T, f x ≠ 0) :
    Pay A I w (k+1) q := by
  induction k generalizing T q with
  | zero =>
    obtain ⟨f,rfl⟩ := card_eq_one.mp hn
    exact pay_one hq hg (hi f (mem_singleton_self _)) (by simpa using hc)
  | succ k ih =>
    obtain ⟨f,hf,R,hr,hr',e⟩ := take_test (show 0 < T.card by omega)
    obtain ⟨l,hl',S,hs,hs',e'⟩ := take_test (show 0 < R.card by omega)
    let t := q*(1-f)*(1-l)
    have ht : IsProduct w t :=
      with_factor (with_factor hq ((V _ _).sub_mem (one_V _ _) (hl _ hf)))
        ((V _ _).sub_mem (one_V _ _) (hl _ (hr hl')))
    have cover (x) (hx : t x ≠ 0) : g x ≠ 0 ∨ ∃ p ∈ S, p x ≠ 0 := by
      have hnz : q x ≠ 0 ∧ f x = 0 ∧ l x = 0 := by
        have hz : ∀ b : K, 1-b ≠ 0 ↔ b = 0 := by decide
        simpa only [t,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,mul_ne_zero_iff,
          hz,and_assoc] using hx
      have hy := hc x hnz.1
      rw [e,e'] at hy
      simpa [hnz.2.1,hnz.2.2] using hy
    refine pay_next hq (hi f hf) (hi l (hr hl'))
      (ih (fun _ hp => hi _ (hr (hs hp))) (fun _ hp => hl _ (hr (hs hp)))
        (by omega) ht cover) ?_
    intro x hx
    by_contra! he
    exact hx (by simp [t,he.1,he.2])

theorem direct (hf : f ∈ I) : Pay A I w 0 f :=
  ⟨∅,by simp,by simp,fun _ h _ => h _ hf⟩

theorem pay_add (h : Pay A I w n q) (hf : f ∈ I) : Pay A I w n (q+f) := by
  obtain ⟨E,he,hE,ht⟩ := h
  exact ⟨E,he,hE,fun D hi hd => (ht D hi hd).add (hi _ hf)⟩

/-- Any one test may have arbitrary degree. In particular it can be a
linear combination using a wide input clause. -/
theorem pay {T : Finset (Func σ)} (hT : Tests T I)
    (hl : ∀ f ∈ T, f ≠ g → f ∈ V σ w) (hg : g ∈ T) :
    Pay A I w (T.card/2) 1 := by
  let R := T.erase g
  have hr : R.card = T.card - 1 := card_erase_of_mem hg
  have hpos := card_pos.mpr (show T.Nonempty from ⟨_,hg⟩)
  have hi (f) (hf : f ∈ R) := hT.1 _ (mem_of_mem_erase hf)
  have hd (f) (hf : f ∈ R) := hl _ (mem_of_mem_erase hf) (ne_of_mem_erase hf)
  have hc (x) : g x ≠ 0 ∨ ∃ f ∈ R, f x ≠ 0 := by
    obtain ⟨f,hf,hx⟩ := hT.2 x
    by_cases h : f = g
    · exact .inl (h ▸ hx)
    exact .inr ⟨_,mem_erase.mpr ⟨h,hf⟩,hx⟩
  by_cases ho : T.card = 1
  · have e : g = 1 := by
      funext x
      have he : R = ∅ := card_eq_zero.mp (by omega)
      have hn : g x ≠ 0 := by simpa [he] using hc x
      exact (show ∀ b : K, b ≠ 0 → b = 1 by decide) _ hn
    rw [ho,← e]
    exact direct (hT.1 _ hg)
  obtain ⟨k,hk⟩ : ∃ k, T.card/2 = k+1 := ⟨T.card/2-1,by omega⟩
  rw [hk]
  by_cases he : R.card = 2*k+1
  · exact pairs (hT.1 _ hg) hi hd he (single (one_V _ _)) (fun x _ => hc x)
  obtain ⟨f,hf,S,hs,hs',hR⟩ := take_test (show 0 < R.card by omega)
  have hr' (x) (hx : (1-f) x ≠ 0) : g x ≠ 0 ∨ ∃ p ∈ S, p x ≠ 0 := by
    have hfx : f x = 0 := (show ∀ b : K, 1-b ≠ 0 → b = 0 by decide) _ hx
    have h := hc x
    rw [hR] at h
    simpa [hfx] using h
  have hp : Pay A I w (k+1) (1-f) :=
    pairs (hT.1 _ hg) (fun _ h => hi _ (hs h)) (fun _ h => hd _ (hs h))
      (by omega) (single ((V _ _).sub_mem (one_V _ _) (hd _ hf))) hr'
  simpa only [sub_add_cancel] using pay_add hp (hi _ hf)

end Ramsey.Critical
