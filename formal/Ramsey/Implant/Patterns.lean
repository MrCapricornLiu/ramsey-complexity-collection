module
public import Ramsey.Implant.Necessary

/-! # Use a whole neighbourhood pattern as the retained set in each part -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

variable {ι X F : Type} [DecidableEq ι] [Field F]
    {g h : BitsGraph (ι × X)} {S T J V W : Finset ι} {i : ι} {z : X}
    {U : Submodule F (X → F)} {r : ℕ}

abbrev Pattern (J : Finset ι) := ↥J → Bool

def colors (g : BitsGraph (ι × X)) (J : Finset ι) (z : X) :
    Mask ι X (Pattern J) := fun i x j => edge g (j,z) (i,x)

def code (J V : Finset ι) : Pattern J := fun j => decide (j.val ∈ V)

def chosen (z : X) (M : Mask ι X (Pattern J)) (q : Pattern J) (w : ι → Option X)
    (i : ι) (x : X) : Prop := ordinary J z i x ∧ (M i x = q ∨ w i = some x)

def ready (U : Submodule F (X → F)) (g : BitsGraph (ι × X)) (z : X)
    (M : Mask ι X (Pattern J)) (r : ℕ) : Prop :=
  ∀ q w, ∀ S : Finset ι, S.card ≤ r → Regular U (active (graph g) (chosen z M q w)) S

def same (g h : BitsGraph (ι × X)) (J : Finset ι) (z : X) : Prop :=
  ∀ i x j y, ordinary J z i x → ordinary J z j y →
    edge g (i,x) (j,y) = edge h (i,x) (j,y)

theorem ready_of_same {M : Mask ι X (Pattern J)} (hs : same g h J z)
    (hg : ready U g z M r) : ready U h z M r := by
  intro q w S hS
  apply regular_at _ (hg q w S hS)
  intro T _ x
  constructor <;> rintro ⟨hx,hv⟩ <;> refine ⟨(clique _).mpr ?_,hv⟩ <;> intro j hj l hl hne
  · rw [← hs _ _ _ _ (hv j hj).1 (hv l hl).1]
    exact (clique _).mp hx _ hj _ hl hne
  · rw [hs _ _ _ _ (hv j hj).1 (hv l hl).1]
    exact (clique _).mp hx _ hj _ hl hne

variable [Fintype X]

theorem ready.expand {M : Mask ι X (Pattern J)} (hg : ready U g z M r)
    (hS : S.card ≤ r) (P : ι → X → Prop) (q : Pattern J)
    (hc : ∀ i ∈ S, ∀ x, ordinary J z i x → M i x = q → P i x) :
    Regular U (active (graph g) (fun i x => ordinary J z i x ∧ P i x)) S := by
  let C := fun i x => ordinary J z i x ∧ M i x = q
  apply Implant.expand (C:=C) (fun i hi x h => ⟨h.1,hc _ hi _ h.1 h.2⟩)
  intro w
  let w' := fun i => if ∃ x, w i = some x ∧ P i x then w i else none
  have he : chosen z M q w' = add C (fun i x => ordinary J z i x ∧ P i x) w := by
    funext i x
    apply propext
    have ht : w' i = some x ↔ w i = some x ∧ P i x := by
      unfold w'
      split
      · rename_i h
        obtain ⟨y,hy,hp⟩ := h
        rw [hy]
        simp only [Option.some.injEq]
        exact ⟨fun e => ⟨e,e ▸ hp⟩,And.left⟩
      · rename_i h
        simp only [reduceCtorEq,false_iff]
        exact fun hx => h ⟨x,hx⟩
    simp only [chosen,add,C,ht]
    tauto
  rw [← he]
  exact hg q w' S hS

theorem exact_test (hs : same g h J z) (hgood : ready U g z (colors g J z) (J.card+1))
    (hi : i ∉ J) (ho : complete h J z) {A : Set X} (ha : ∀ x, links h J z i x ↔ x ∈ A)
    (hw : ∀ V ⊆ J, ∀ j x, ordinary J z j x → (V ≠ J ∨ j ≠ i) →
      colors g J z j x = code J V → links h V z j x) :
    Through U h (J.card+1) ↔ Spectrum.Determines U A := by
  refine ⟨necessary ho hi ha,fun hu => reinsert ho ?_⟩
  intro V hv S _ hr
  by_cases hcase : V = J ∧ i ∈ S
  · obtain ⟨rfl,hit⟩ := hcase
    have he : S = {i} := eq_singleton_iff_unique_mem.mpr
      ⟨hit,fun _ hj => card_le_one.mp (by omega : S.card ≤ 1) _ hj _ hit⟩
    rw [he]
    exact single hi ha hu
  have h' := ready_of_same hs hgood
  have hp := h'.expand (S:=S) (by omega) (links h V z) (code J V)
    (fun j hj x hx => hw V hv j x hx (or_iff_not_imp_left.mpr fun he he' =>
      hcase ⟨not_not.mp he,he' ▸ hj⟩))
  simpa [stage] using hp

end Ramsey.Implant
