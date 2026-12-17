module
public import Ramsey.Critical.Challenge

/-! # Extracting tests from arbitrary strict-input product DAGs

On the common zero set of the accumulated tests, every line so far
agrees with an element of the input span. At each strict rank increase
two new tests force the new line to vanish there.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}

theorem raw_iff (f : Func σ) : Raw A {x | f x ≠ 0} ↔ f ∈ A := by
  refine ⟨?_,fun h => ⟨f,h,rfl⟩⟩
  rintro ⟨p,hp,h⟩
  suffices f = p by rwa [this]
  funext x
  exact (show ∀ a b : K, (a ≠ 0 ↔ b ≠ 0) → a = b by decide) _ _ (Set.ext_iff.mp h x)

namespace Extract

def agrees (I : Space σ) (T : Finset (Func σ)) (f : Func σ) : Prop :=
  ∃ p ∈ I, ∀ x, (∀ t ∈ T, t x = 0) → f x = p x

theorem agrees_span {I : Space σ} {T : Finset (Func σ)} {P : Set (Func σ)}
    (h : ∀ f ∈ P, agrees I T f) : ∀ f ∈ span K P, agrees I T f := by
  intro f hf
  refine Submodule.span_induction (p:=fun g _ => agrees I T g) h
    ⟨0,I.zero_mem,fun _ _ => rfl⟩ ?_ ?_ hf
  · rintro f g _ _ ⟨p,hp,ep⟩ ⟨q,hq,eq⟩
    exact ⟨p+q,I.add_mem hp hq,fun x hx => by simp [ep x hx,eq x hx]⟩
  · rintro a f _ ⟨p,hp,ep⟩
    exact ⟨a • p,I.smul_mem a hp,fun x hx => by simp [ep x hx]⟩

variable (π : ProductProof (Raw A) w n)

def start : Set (Func σ) := A ∩ Set.range π.line

def seen (k : ℕ) : Set (Func σ) := start π ∪ {f | ∃ i : Fin n, i.val < k ∧ π.line i = f}

def layer (k : ℕ) : Space σ := span K (seen π k)

theorem at_zero : layer π 0 = span K (start π) := by
  have e : seen π 0 = start π := by ext; simp [seen]
  rw [layer,e]

theorem succ (i : Fin n) : seen π (i.val+1) = insert (π.line i) (seen π i.val) := by
  ext f
  simp only [seen,Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff]
  constructor
  · rintro (h|⟨j,hj,rfl⟩)
    · exact .inr (.inl h)
    by_cases e : j=i
    · exact .inl (by rw [e])
    exact .inr (.inr ⟨j,by omega,rfl⟩)
  · rintro (rfl|h|⟨j,hj,rfl⟩)
    · exact .inr ⟨i,by omega,rfl⟩
    · exact .inl h
    exact .inr ⟨j,by omega,rfl⟩

theorem step {I : Space σ} (i : Fin n) (hi : π.line i ∉ layer π i.val)
    {T : Finset (Func σ)} (hT : ∀ f ∈ T, f ∈ I)
    (h : ∀ f ∈ layer π i.val, agrees I T f) :
    ∃ U : Finset (Func σ), (∀ f ∈ U, f ∈ I) ∧ U.card ≤ T.card + 2 ∧
      ∀ f ∈ layer π (i.val+1), agrees I U f := by
  rcases π.rule i with h₀ | ⟨j,k,hj,hk,r⟩
  · exact False.elim (hi (subset_span (show π.line i ∈ seen π i.val from
      .inl ⟨(raw_iff _).mp h₀,i,rfl⟩)))
  obtain ⟨p,hp,ep⟩ := h (π.line j) (subset_span (.inr ⟨j,hj,rfl⟩))
  obtain ⟨q,hq,eq⟩ := h (π.line k) (subset_span (.inr ⟨k,hk,rfl⟩))
  refine ⟨insert p (insert q T),by simpa [hp,hq] using hT,?_,?_⟩
  · have := card_insert_le p (insert q T)
    have := card_insert_le q T
    omega
  rw [layer,succ]
  apply agrees_span
  rintro f (rfl|hf)
  · refine ⟨0,I.zero_mem,fun x hx => ?_⟩
    simp only [forall_mem_insert] at hx
    by_contra hn
    exact (r x hn).elim (fun h' => h' ((ep x hx.2.2).trans hx.1))
      (fun h' => h' ((eq x hx.2.2).trans hx.2.1))
  obtain ⟨z,hz,ez⟩ := h f (subset_span hf)
  exact ⟨z,hz,fun x hx => ez x fun f hf => hx f (mem_insert_of_mem (mem_insert_of_mem hf))⟩

variable [Fintype σ]

theorem invariant (k : ℕ) (hk : k ≤ n) :
    ∃ T : Finset (Func σ), (∀ f ∈ T, f ∈ span K (start π)) ∧
      T.card + 2 * finrank K (span K (start π)) ≤ 2 * finrank K (layer π k) ∧
      ∀ f ∈ layer π k, agrees (span K (start π)) T f := by
  induction k with
  | zero =>
    rw [at_zero]
    exact ⟨∅,by simp,by simp,fun f hf => ⟨f,hf,fun _ _ => rfl⟩⟩
  | succ k ih =>
    obtain ⟨T,hT,hc,h⟩ := ih (by omega)
    let i : Fin n := ⟨k,hk⟩
    have e : layer π (k+1) = span K (insert (π.line i) (seen π k)) :=
      congrArg (span K) (succ π i)
    have hle : layer π k ≤ layer π (k+1) := e.symm ▸ span_mono (Set.subset_insert _ _)
    by_cases hi : π.line i ∈ layer π k
    · have he : layer π (k+1) = layer π k := by
        refine le_antisymm ?_ hle
        rw [e]
        exact span_le.mpr (Set.insert_subset hi subset_span)
      rw [he]
      exact ⟨T,hT,hc,h⟩
    have hlt : layer π k < layer π (k+1) := by
      refine lt_of_le_not_ge hle fun h' => hi (h' ?_)
      rw [e]
      exact subset_span (Set.mem_insert _ _)
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨U,hU,hu,h'⟩ := step π i hi hT h
    exact ⟨U,hU,by omega,h'⟩

theorem in_dictionary : layer π n ≤ span K (π.used : Set (Func σ)) := by
  apply span_le.mpr
  have h (i) : π.line i ∈ span K (π.used : Set (Func σ)) := by
    rw [π.shape]
    apply Submodule.sum_mem
    intro j _
    by_cases hz : π.term i j = 0
    · rw [hz]
      exact zero_mem _
    exact subset_span ((π.mem_used _).mpr ⟨hz,i,j,rfl⟩)
  rintro f (⟨_,i,rfl⟩|⟨i,_,rfl⟩)
  · exact h i
  · exact h i

theorem tests : ∃ B T : Finset (Func σ), (↑B : Set (Func σ)) ⊆ A ∧
    Tests T (span K (↑B : Set (Func σ))) ∧
    finrank K (span K (↑B : Set (Func σ))) + T.card/2 ≤ π.used.card := by
  obtain ⟨T,hT,hc,h⟩ := invariant π n le_rfl
  obtain ⟨i,hi⟩ := π.root
  have h1 : (1 : Func σ) ∈ layer π n := subset_span (.inr ⟨i,i.isLt,hi⟩)
  obtain ⟨p,hp,he⟩ := h _ h1
  have hf := (Submodule.finrank_mono (in_dictionary π)).trans
    (finrank_span_finset_le_card (R:=K) π.used)
  obtain ⟨B,hB⟩ : ∃ B : Finset (Func σ), (↑B : Set (Func σ)) = start π :=
    ⟨_,Set.coe_toFinset _⟩
  refine ⟨B,insert p T,?_⟩
  rw [hB]
  refine ⟨Set.inter_subset_left,?_⟩
  refine ⟨⟨by simpa [hp] using hT,?_⟩,?_⟩
  · intro x
    by_contra! hx
    simp only [forall_mem_insert] at hx
    exact one_ne_zero ((he x hx.2).trans hx.1)
  have := card_insert_le p T
  omega

end Extract

theorem lower [Fintype σ] {t : ℕ} (h : t ∈ Counts A w) : ∃ s ∈ Prices A, s ≤ t := by
  obtain ⟨_,π,rfl⟩ := h
  obtain ⟨B,T,hB,hT,hc⟩ := Extract.tests π
  exact ⟨_,⟨B,T,hB,hT,rfl⟩,hc⟩

end Ramsey.Critical
