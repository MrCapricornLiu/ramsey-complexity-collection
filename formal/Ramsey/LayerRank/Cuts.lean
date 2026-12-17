module
public import Ramsey.LayerRank.Direction

/-! # Cuts, prescribed ranks, and defect extrema -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} [LinearOrder I] {h : ℕ} {S P Q J e : Finset I} {i : I}

def atCut (x : World I h) (S P : Finset I) : ℕ :=
  nullity (lead false x) P + nullity (mate false x) (S \ P)

def defect (x : World I h) (S : Finset I) : ℕ :=
  (prefixes S).sup (atCut x S)

theorem pre_sub (hp : P ∈ prefixes S) : P ⊆ S := mem_powerset.mp (mem_filter.mp hp).1

theorem empty_pre (S : Finset I) : ∅ ∈ prefixes S := by simp [prefixes]

theorem full_pre (S : Finset I) : S ∈ prefixes S :=
  mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fun _ _ _ hj _ => hj⟩

theorem pre_chain (hp : P ∈ prefixes S) (hq : Q ∈ prefixes S) : P ⊆ Q ∨ Q ⊆ P := by
  by_cases h : P ⊆ Q
  · exact Or.inl h
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
  right
  intro j hj
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hn ((mem_filter.mp hq).2 j hj i (pre_sub hp hi) h)).elim
  · exact hi
  · exact (mem_filter.mp hp).2 i hi j (pre_sub hq hj) h

theorem pre_card (S : Finset I) : (prefixes S).card ≤ S.card+1 := by
  rw [← card_range (S.card + 1)]
  apply card_le_card_of_injOn Finset.card
  · intro P hP
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (pre_sub hP)))
  · intro P hP Q hQ he
    rcases pre_chain hP hQ with h | h
    · exact eq_of_subset_of_card_le h he.ge
    · exact (eq_of_subset_of_card_le h he.le).symm

theorem atCut_rank (x : World I h) (hP : P ⊆ S) :
    rk (lead false x) P + rk (mate false x) (S \ P) + atCut x S P = S.card := by
  unfold atCut
  have := rk_nullity (lead false x) P
  have := rk_nullity (mate false x) (S \ P)
  have := card_sdiff_add_card_eq_card hP
  omega

theorem defect_le (x : World I h) (S : Finset I) : defect x S ≤ S.card := by
  apply Finset.sup_le
  intro P hP
  have := atCut_rank x (pre_sub hP)
  omega

theorem defect_row (x : World I h) (S : Finset I) :
    nullity (lead false x) S ≤ defect x S := by
  have he : atCut x S S ≤ defect x S := Finset.le_sup (f := atCut x S) (full_pre S)
  exact (Nat.le_add_right _ _).trans he

theorem defect_col (x : World I h) (S : Finset I) :
    nullity (mate false x) S ≤ defect x S := by
  have he : atCut x S ∅ ≤ defect x S := Finset.le_sup (f := atCut x S) (empty_pre S)
  rw [atCut, sdiff_empty] at he
  exact (Nat.le_add_left _ _).trans he

theorem maximizing_pre (x : World I h) (S : Finset I) :
    ∃ P ∈ prefixes S, defect x S = atCut x S P :=
  exists_mem_eq_sup _ ⟨∅, empty_pre S⟩ _

theorem reverse_prior (hp : P ∈ prefixes S) (hi : i ∈ S \ P) :
    prior true P i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  exact (mem_sdiff.mp hi).2 ((mem_filter.mp hp).2 j hj i (mem_sdiff.mp hi).1 hb)

theorem reverse_sep (hp : P ∈ prefixes S) (hi : i ∈ S \ P) (x : World I h) :
    sep true x P i = rk (lead false x) P := by
  rw [sep, prior_later _ _ (mem_sdiff.mp hi).2, reverse_prior hp hi, rk_empty,
    zero_add, sdiff_empty, mate_true]

theorem prior_sub (c : Bool) (J : Finset I) (i : I) : prior c J i ⊆ J :=
  filter_subset _ _

theorem later_sub (c : Bool) (J : Finset I) (i : I) : later c J i ⊆ J :=
  filter_subset _ _

theorem prior_pre (J : Finset I) (i : I) : prior false J i ∈ prefixes J := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (prior_sub _ _ _), ?_⟩
  intro j hj k hk hkj
  have hji : j < i := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨hk,hkj.trans hji⟩

theorem sep_defect (x : World I h) (hi : i ∉ J) :
    J.card - defect x J ≤ sep false x J i := by
  have he : atCut x J (prior false J i) ≤ defect x J :=
    Finset.le_sup (f := atCut x J) (prior_pre J i)
  have := atCut_rank x (prior_sub false J i)
  rw [sep, prior_later _ _ hi]
  omega

theorem sep_pair {x : World I h} (hi : i ∉ J) (he : e ⊆ J)
    (h₂ : e.card = 2) (h₀ : loss x e = 0) : 2 ≤ sep false x J i := by
  let P := prior false J i
  have hs : e \ P ⊆ J \ P := fun _ hj =>
    mem_sdiff.mpr ⟨he (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
  have h₁ := rk_mono (lead false x) (show e ∩ P ⊆ P from inter_subset_right)
  have h₃ := rk_mono (mate false x) hs
  have h₄ := nullity_mono (lead false x) (show e ∩ P ⊆ e from inter_subset_left)
  have h₅ := nullity_mono (mate false x) (show e \ P ⊆ e from sdiff_subset)
  have h₆ := rk_nullity (lead false x) (e ∩ P)
  have h₇ := rk_nullity (mate false x) (e \ P)
  have h₈ := card_sdiff_add_card_inter e P
  rw [sep, prior_later _ _ hi]
  unfold loss at h₀
  change 2 ≤ rk (lead false x) P + rk (mate false x) (J \ P)
  omega

theorem disjoint_diff (S J : Finset I) : Disjoint (S \ J) J :=
  disjoint_left.mpr (fun _ hi => (mem_sdiff.mp hi).2)

omit [LinearOrder I] in
theorem pin_eq {X : Type} (x y : I → X) (hi : i ∈ J) : pin J x y i = x i := by
  unfold pin
  rw [ite_eq_left hi]

theorem pin_update {X : Type} (x y : I → X) (hi : i ∉ J) (p : X) :
    pin J x (update y i p) = update (pin J x y) i p := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [pin, hi]
  · rw [update_of_ne hj, pin, update_of_ne hj]
    rfl

theorem sep_pin (c : Bool) (x y : World I h) (J : Finset I) (i : I) :
    sep c (pin J x y) J i = sep c x J i := by
  unfold sep
  refine congrArg₂ (· + ·) (rk_congr ?_) (rk_congr ?_)
  · intro j hj
    rw [lead, lead, pin_eq x y (prior_sub _ _ _ hj)]
  · intro j hj
    rw [mate, mate, pin_eq x y (later_sub _ _ _ hj)]

end Ramsey.LayerRank
