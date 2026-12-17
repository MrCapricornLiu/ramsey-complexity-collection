module
public import Ramsey.Triangular.Goal
public import Ramsey.Triangular.One

/-! # Using the ordered layers and two remaining colours -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards
variable {t r n : ℕ}

def layerEdge (x : Labels (Fin n) t r) (e : Site n) (l : Fin r) : Prop :=
  ∀ i ∈ e, ∀ j ∈ e, i < j → dotProduct (row x l i) (col x l j) = 0

def tint (x : Labels (Fin n) t r) (c : Paint n) (e : Site n) : Fin r ⊕ Bool :=
  if h : ∃ l, layerEdge x e l then Sum.inl h.choose else Sum.inr (c e)

theorem first_tint {x : Labels (Fin n) t r} {c : Paint n} {e : Site n}
    {l : Fin r} (h : tint x c e = Sum.inl l) : layerEdge x e l := by
  unfold tint at h
  split at h
  · rename_i he
    rw [←Sum.inl.inj h]
    exact he.choose_spec
  · contradiction

theorem last_tint {x : Labels (Fin n) t r} {c : Paint n} {e : Site n}
    {b : Bool} (h : tint x c e = Sum.inr b) : c e = b ∧ ∀ l, ¬layerEdge x e l := by
  unfold tint at h
  split at h
  · contradiction
  · rename_i he
    exact ⟨Sum.inr.inj h, fun l hl => he ⟨l,hl⟩⟩

theorem avoid_layer (ht : 1 ≤ t) {x : Labels (Fin n) t r} {S : Site n}
    (hS : S.card = t) (l : Fin r) (c : Paint n) :
    ∃ e ∈ pairs S, tint x c e ≠ Sum.inl l := by
  by_contra! h
  let z (i : Fin n) := x i l
  have hcl : (ordered z).IsClique (S : Set (Fin n)) := by
    have he (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∈ S) (hij : i < j) :
        (ordered z).Adj i j := by
      apply (ordered_adj _ hij).mpr
      have h₁ : ({i,j} : Site n) ∈ pairs S := by
        simp [pairs,mem_powersetCard,hij.ne,insert_subset_iff,hi,hj]
      exact first_tint (h _ h₁) i (by simp) j (by simp) hij
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact he i hi j hj h'
    · exact (he j hj i hi h').symm
  have hv := (ordered_basis z S hcl).fintype_card_le_finrank
  have ha : S.card ≤ t-1 := by simpa [K,Addr] using hv
  omega

theorem avoid_last {x : Labels (Fin n) t r} {S : Site n} {c : Paint n}
    (hS : free x S → ∀ b, ∃ e ∈ pairs S, c e ≠ b) (b : Bool) :
    ∃ e ∈ pairs S, tint x c e ≠ Sum.inr b := by
  by_contra! h
  have hf : free x S := by
    intro l i hi j hj hij
    have h₁ : ({i,j} : Site n) ∈ pairs S := by
      simp [pairs,mem_powersetCard,hij.ne,insert_subset_iff,hi,hj]
    refine bit_one fun h₀ => (last_tint (h _ h₁)).2 l ?_
    intro u hu v hv huv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | exact h₀ | omega
  obtain ⟨e,he,hc⟩ := hS hf b
  exact hc (last_tint (h _ he)).1

theorem from_finish {l : ℕ} (hl : r+2 = l) (ht : 1 ≤ t)
    (h : Finish t r n) :
    ∃ N : ℕ, (n:ℝ) * (1-1/(t:ℝ)^2) ≤ (N:ℝ) ∧ Avoids t l N := by
  obtain ⟨x,U,c,hU,hc⟩ := h
  let f : Fin U.card ↪ Fin n :=
    ⟨fun i => (U.equivFin.symm i).val,
     fun i j hij => U.equivFin.symm.injective (Subtype.ext hij)⟩
  let g : (Fin r ⊕ Bool) ≃ Fin l := Fintype.equivFinOfCardEq (by simp [hl])
  refine ⟨U.card,hU,fun e => g (tint x c (e.map f)),?_⟩
  intro S hS a
  have hs : (S.map f).card = t := (card_map _).trans hS
  have hu : S.map f ⊆ U := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (U.equivFin.symm j).property
  have hv : ∃ e ∈ pairs (S.map f), tint x c e ≠ g.symm a := by
    rcases g.symm a with j|b
    · exact avoid_layer (x := x) ht hs j c
    · exact avoid_last (hc _ hu hs) b
  obtain ⟨e,he,hne⟩ := hv
  obtain ⟨he,hk⟩ := mem_powersetCard.mp he
  let E := S.filter (fun i => f i ∈ e)
  have hh : E.map f = e := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hj).2
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp (he hi)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨hj,hi⟩,rfl⟩
  have hE : E.card = 2 := by rw [←card_map (s := E) f, hh,hk]
  exact ⟨E,mem_powersetCard.mpr ⟨filter_subset _ _,hE⟩,
    fun hq => hne (by rw [←hh]; exact g.eq_symm_apply.mpr hq)⟩

end Ramsey.Triangular
