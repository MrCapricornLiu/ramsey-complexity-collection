module
public import Ramsey.LayerRank.Coin

/-! # Two directions for exposing an ordered set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} {h : ℕ}

abbrev World (I : Type) (h : ℕ) := I → Cell h 0

def reflectCell (p : Cell h 0) : Cell h 0 :=
  ⟨(p.w,p.u,p.z), (dotProduct_comm _ _).trans p.diag⟩

def turn (c : Bool) : Equiv.Perm (Cell h 0) :=
  if c then Involutive.toPerm reflectCell (fun _ => rfl) else Equiv.refl _

def lead (c : Bool) (x : World I h) (i : I) := (turn c (x i)).u
def mate (c : Bool) (x : World I h) (i : I) := (turn c (x i)).w

@[simp] theorem lead_true (x : World I h) : lead true x = mate false x := rfl
@[simp] theorem mate_true (x : World I h) : mate true x = lead false x := rfl

def loss (x : World I h) (A : Finset I) : ℕ :=
  nullity (lead false x) A + nullity (mate false x) A

theorem loss_mono (x : World I h) {A B : Finset I} (hAB : A ⊆ B) : loss x A ≤ loss x B :=
  Nat.add_le_add (nullity_mono _ hAB) (nullity_mono _ hAB)

theorem loss_congr {x y : World I h} {A : Finset I} (hxy : ∀ i ∈ A, x i = y i) :
    loss x A = loss y A := by
  unfold loss
  exact congrArg₂ (· + ·) (nullity_congr (fun i hi => by rw [lead, lead, hxy i hi]))
    (nullity_congr (fun i hi => by rw [mate, mate, hxy i hi]))

variable [LinearOrder I] {c : Bool} {A C J S : Finset I} {i : I}

def before (c : Bool) (i j : I) : Prop := if c then j < i else i < j

def prior (c : Bool) (J : Finset I) (i : I) := J.filter (fun j => before c j i)
def later (c : Bool) (J : Finset I) (i : I) := J.filter (fun j => before c i j)

theorem before_ne {j : I} (hj : before c j i) : j ≠ i := by
  intro he
  subst j
  cases c <;> simp [before] at hj

theorem prior_later (c : Bool) (J : Finset I) {i : I} (hi : i ∉ J) :
    later c J i = J \ prior c J i := by
  ext j
  by_cases hj : j ∈ J
  · have hne : j ≠ i := by rintro rfl; contradiction
    rcases lt_or_gt_of_ne hne with hl | hl <;> cases c <;>
      simp [prior, later, hj, before, hl, not_lt_of_ge hl.le]
  · simp [prior, later, hj]

theorem last_in (c : Bool) (A : Finset I) (ha : A.Nonempty) :
    ∃ i ∈ A, ∀ j ∈ A.erase i, before c j i := by
  cases c
  · refine ⟨A.max' ha, A.max'_mem ha, fun j hj => ?_⟩
    exact lt_of_le_of_ne (A.le_max' j (mem_erase.mp hj).2) (mem_erase.mp hj).1
  · refine ⟨A.min' ha, A.min'_mem ha, fun j hj => ?_⟩
    exact lt_of_le_of_ne (A.min'_le j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm

def clean (x : World I h) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → dotProduct (x i).u (x j).w = 1

theorem clean_oriented {x : World I h} (hx : clean x S)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (he : before c i j) :
    dotProduct (lead c x i) (mate c x j) = 1 := by
  cases c
  · exact hx _ hi _ hj he
  · exact (dotProduct_comm _ _).trans (hx _ hj _ hi he)

@[simp] theorem clean_empty (x : World I h) : clean x ∅ := by simp [clean]

theorem clean_erase (x : World I h) (p : Cell h 0) (hi : i ∉ S)
    (hp : clean (update x i p) (insert i S)) : clean x S := by
  intro j hj k hk hjk
  have he := hp j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hjk
  rwa [update_of_ne (ne_of_mem_of_not_mem hj hi),
    update_of_ne (ne_of_mem_of_not_mem hk hi)] at he

theorem clean_fits (x : World I h) (p : Cell h 0) (ha : ∀ j ∈ A, before c j i)
    (hp : clean (update x i p) (insert i (A ∪ J))) :
    fits (lead c x) (mate c x) (A ∪ prior c J i) (later c J i) (turn c p) := by
  have hi : i ∈ insert i (A ∪ J) := mem_insert_self _ _
  constructor
  · intro j hj
    have h₁ : j ∈ insert i (A ∪ J) ∧ before c j i := by
      rcases mem_union.mp hj with h | h
      · exact ⟨mem_insert_of_mem (mem_union_left _ h), ha j h⟩
      · obtain ⟨hj,hb⟩ := mem_filter.mp h
        exact ⟨mem_insert_of_mem (mem_union_right _ hj), hb⟩
    have he := clean_oriented hp h₁.1 hi h₁.2
    rw [lead, mate, update_self, update_of_ne (before_ne h₁.2)] at he
    exact he
  · intro j hj
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    have he := clean_oriented hp hi (mem_insert_of_mem (mem_union_right _ hj)) hb
    rw [lead, mate, update_self, update_of_ne (before_ne hb).symm] at he
    exact (dotProduct_comm _ _).trans he

theorem lead_update (c : Bool) (x : World I h) (p : Cell h 0) (hi : i ∉ S) :
    space (lead c (update x i p)) S = space (lead c x) S :=
  space_congr fun _ hj => by rw [lead, lead, update_of_ne (ne_of_mem_of_not_mem hj hi)]

theorem gain_update (c : Bool) (x : World I h) (p : Cell h 0) (hi : i ∉ A ∪ C) :
    gain (lead c (update x i p)) (insert i A) C =
      if (turn c p).u ∈ space (lead c x) (A ∪ C) then gain (lead c x) A C
      else gain (lead c x) A C + 1 := by
  have hC : i ∉ C := fun hc => hi (mem_union_right _ hc)
  have h₁ : rk (lead c (update x i p)) C = rk (lead c x) C := by
    rw [rk, rk, lead_update c x p hC]
  have h₂ : rk (lead c (update x i p)) (A ∪ C) = rk (lead c x) (A ∪ C) := by
    rw [rk, rk, lead_update c x p hi]
  have h₃ : lead c (update x i p) i ∈ space (lead c (update x i p)) (A ∪ C) ↔
      (turn c p).u ∈ space (lead c x) (A ∪ C) := by
    rw [lead_update c x p hi, lead, update_self]
  unfold gain
  rw [insert_union, h₁]
  split_ifs with he
  · rw [rk_insert_mem (h₃.mpr he), h₂]
  · rw [rk_insert_notMem (mt h₃.mp he), h₂]
    have := rk_mono (lead c x) (show C ⊆ A ∪ C from subset_union_right)
    omega

/-- Rank already imposed by the fixed positions on both sides of a new slot. -/
def sep (c : Bool) (x : World I h) (J : Finset I) (i : I) : ℕ :=
  rk (lead c x) (prior c J i) + rk (mate c x) (later c J i)

theorem fits_growth (hh : 0 < h) (x : World I h) (A : Finset I)
    (hc : prior c J i ⊆ C) {q : ℕ} (hq : q ≤ sep c x J i) :
    (𝔼 p : Cell h 0, mark (fits (lead c x) (mate c x) (A ∪ prior c J i)
      (later c J i) p ∧ p.u ∉ space (lead c x) (A ∪ C))) ≤
      adjust h * two (-(↑(gain (lead c x) A C + q) : ℝ)) := by
  apply cell_growth hh _ _ _ _ _ (union_subset_union_right hc)
  have := gain_previous (lead c x) A hc
  unfold sep at hq
  omega

theorem fits_stall (hh : 0 < h) (x : World I h) (c : Bool) (i : I)
    (A C J : Finset I) :
    (𝔼 p : Cell h 0, mark (fits (lead c x) (mate c x) (A ∪ prior c J i)
      (later c J i) p ∧ p.u ∈ space (lead c x) (A ∪ C))) ≤
      adjust h * two ((C.card:ℝ) + 1 - h) := by
  apply cell_stall hh
  exact (rk_union_card (lead c x) A C).trans
    (Nat.add_le_add_right (rk_mono _ subset_union_left) _)

end Ramsey.LayerRank
