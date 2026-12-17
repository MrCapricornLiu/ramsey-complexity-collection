module
public import Mathlib

@[expose] public section

/-! # An upper bound on respectful boundary expansion

The left vertices group constraints, the right vertices group variables, and
a position records a common block of variables. Two positions that can be
distinguished by a right vertex have a constraint group witnessing their
collision. When the positions witness different unique neighbors in the
boundary, adding the collision group removes both positions from a cover
of the non-selector boundary.
-/

noncomputable section
open scoped Classical
open Finset

namespace Ramsey.Boundary

/-- Abstract incidence data. Adjacency can include additional edges, including
those caused by a selector. Each left vertex has one witness on at most two
positions. The collision witness can be a different left vertex. -/
structure Incidence (α β ι : Type) [Fintype β] (m Δ : ℕ) where
  P : α → Finset ι
  W : α → Finset ι
  R : β → Finset ι
  Y : Finset β
  adjacent : α → β → Prop
  respectful : α → β → Prop
  witness_sub : ∀ u, W u ⊆ P u
  witness_card : ∀ u, (W u).card ≤ 2
  selector_card : Y.card ≤ Δ
  frequency : ∀ i, (univ.filter (fun v => i ∈ R v)).card ≤ m * Δ
  touch : ∀ {u v i}, i ∈ P u → i ∈ R v → adjacent u v
  witness : ∀ {u v}, v ∉ Y → respectful u v → ∃ i ∈ W u, i ∈ R v
  collision : ∀ {v i j}, i ∈ R v → j ∉ R v →
    ∃ u, i ∈ P u ∧ j ∈ P u ∧
      ∀ w ∉ Y, respectful u w → i ∈ R w ∨ j ∈ R w

namespace Incidence

variable {α β ι : Type} [Fintype β] {m Δ s : ℕ}
variable (G : Incidence α β ι m Δ)

/-- The unique adjacent vertex in `S` must be respectful. Uniqueness counts
all adjacent vertices, regardless of whether their edges are respectful. -/
structure Owner (S : Finset α) (v : β) (u : α) : Prop where
  mem : u ∈ S
  adj : G.adjacent u v
  resp : G.respectful u v
  unique : ∀ x ∈ S, G.adjacent x v → x = u

def boundary (S : Finset α) : Finset β :=
  univ.filter (fun v => ∃ u, G.Owner S v u)

theorem mem_boundary {S : Finset α} {v : β} :
    v ∈ G.boundary S ↔ ∃ u ∈ S, G.adjacent u v ∧ G.respectful u v ∧
      ∀ x ∈ S, G.adjacent x v → x = u := by
  constructor
  · intro hv
    obtain ⟨u, hu⟩ := (mem_filter.mp hv).2
    exact ⟨u, hu.mem, hu.adj, hu.resp, hu.unique⟩
  · rintro ⟨u, hu, hadj, hresp, huniq⟩
    exact mem_filter.mpr ⟨mem_univ _, u, hu, hadj, hresp, huniq⟩

/-- Each non-selector boundary vertex meets the cover inside its unique
neighbor's position set. -/
private def Covers (S : Finset α) (C : Finset ι) : Prop :=
  ∀ v ∉ G.Y, ∀ u, G.Owner S v u → ∃ i ∈ C, i ∈ G.P u ∧ i ∈ G.R v

variable {S : Finset α} {C : Finset ι}

private theorem cover_bound (hC : G.Covers S C) (hcard : C.card ≤ 2) :
    (G.boundary S).card ≤ (2*m+1)*Δ := by
  let F (i : ι) := univ.filter (fun v => i ∈ G.R v)
  have hsub : G.boundary S ⊆ G.Y ∪ C.biUnion F := by
    intro v hv
    by_cases hy : v ∈ G.Y
    · exact mem_union_left _ hy
    obtain ⟨u, hu⟩ := (mem_filter.mp hv).2
    obtain ⟨i, hi, _, hv'⟩ := hC v hy u hu
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hv'⟩⟩)
  calc
    _ ≤ G.Y.card + (C.biUnion F).card := (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ Δ + 2 * (m * Δ) := Nat.add_le_add G.selector_card
      ((card_biUnion_le_card_mul C F _ (fun i _ => G.frequency i)).trans
        (Nat.mul_le_mul_right _ hcard))
    _ = (2*m+1)*Δ := by ring

/-- If a single left vertex owned every non-selector boundary vertex, its
witness positions alone would give the required bound. -/
private theorem two_owners (h : (2*m+1)*Δ < (G.boundary S).card) :
    ∃ v ∉ G.Y, ∃ u, G.Owner S v u ∧ ∃ w ∉ G.Y, ∃ x, G.Owner S w x ∧ u ≠ x := by
  have hex : ∃ v ∉ G.Y, ∃ u, G.Owner S v u := by
    by_contra hn
    apply h.not_ge (G.cover_bound (C := ∅) ?_ (by simp))
    exact fun v hv u hu => (hn ⟨v, hv, u, hu⟩).elim
  obtain ⟨v, hv, u, hu⟩ := hex
  refine ⟨v, hv, u, hu, ?_⟩
  by_contra hn
  apply h.not_ge (G.cover_bound (C := G.W u) ?_ (G.witness_card u))
  intro w hw x hx
  have he : u = x := by
    by_contra hne
    exact hn ⟨w, hw, x, hx, hne⟩
  subst x
  obtain ⟨i, hi, hiw⟩ := G.witness hw hx.resp
  exact ⟨i, hi, G.witness_sub u hi, hiw⟩

private theorem initial_cover (S : Finset α) : G.Covers S (S.biUnion G.W) := by
  intro v hv u hu
  obtain ⟨i, hi, hiv⟩ := G.witness hv hu.resp
  exact ⟨i, mem_biUnion.mpr ⟨u, hu.mem, hi⟩, G.witness_sub u hi, hiv⟩

/-- Add a collision witness for two positions with different owners. Any
non-selector boundary vertex afterward already had a neighbor in `S`,
so its unique neighbor cannot be the newly added vertex. -/
private theorem extend_cover (hC : G.Covers S C) (h : (2*m+1)*Δ < (G.boundary S).card) :
    ∃ y ∉ S, ∃ D, G.Covers (insert y S) D ∧ D.card + 2 = C.card := by
  obtain ⟨v, hv, u, hu, w, hw, x, hx, hux⟩ := G.two_owners h
  obtain ⟨i, hi, hiu, hiv⟩ := hC v hv u hu
  obtain ⟨j, hj, hjx, hjw⟩ := hC w hw x hx
  have hjv : j ∉ G.R v := fun hjv =>
    hux (hu.unique x hx.mem (G.touch hjx hjv)).symm
  have hij : i ≠ j := fun e => hjv (e ▸ hiv)
  obtain ⟨y, hiy, hjy, hcol⟩ := G.collision hiv hjv
  have hy : y ∉ S := fun hys =>
    hux ((hu.unique y hys (G.touch hiy hiv)).symm.trans
      (hx.unique y hys (G.touch hjy hjw)))
  refine ⟨y, hy, C \ {i, j}, ?_, ?_⟩
  · intro a ha b hb
    have old : ∃ t ∈ S, G.adjacent t a := by
      rcases mem_insert.mp hb.mem with he | hmem
      · rcases hcol a ha (he ▸ hb.resp) with hia | hja
        · exact ⟨u, hu.mem, G.touch hiu hia⟩
        · exact ⟨x, hx.mem, G.touch hjx hja⟩
      · exact ⟨b, hmem, hb.adj⟩
    obtain ⟨t, ht, hta⟩ := old
    have hbs : b ∈ S := (hb.unique t (mem_insert_of_mem ht) hta) ▸ ht
    have hna : ¬G.adjacent y a := fun hya =>
      hy ((hb.unique y (mem_insert_self _ _) hya).symm ▸ hbs)
    have hb' : G.Owner S a b :=
      ⟨hbs, hb.adj, hb.resp, fun z hz => hb.unique z (mem_insert_of_mem hz)⟩
    obtain ⟨k, hk, hkb, hka⟩ := hC a ha b hb'
    refine ⟨k, mem_sdiff.mpr ⟨hk, ?_⟩, hkb, hka⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact hna (G.touch hiy hka)
    · exact hna (G.touch hjy hka)
  · have hpair : ({i, j} : Finset ι) ⊆ C := insert_subset hi (singleton_subset_iff.mpr hj)
    have hsize : ({i, j} : Finset ι).card = 2 := by simp [hij]
    rw [card_sdiff_of_subset hpair, ← hsize, Nat.sub_add_cancel (card_le_card hpair)]

variable [Fintype α]

/-- At every scale `s`, a subset of between half that size and the full size
has respectful boundary at most `(2*m+1)*Δ`. Start at `⌈s/2⌉` left vertices
and maximize the size subject to a cover budget that drops by two per step. -/
theorem cap (hs : 1 ≤ s) (hα : s ≤ Fintype.card α) :
    ∃ S : Finset α, s ≤ 2*S.card ∧ S.card ≤ s ∧ (G.boundary S).card ≤ (2*m+1)*Δ := by
  let A := (univ : Finset α).powerset.filter (fun S =>
    s ≤ 2*S.card ∧ S.card ≤ s ∧ ∃ C, G.Covers S C ∧ C.card + 2*S.card ≤ 2*s+2)
  have hA (S : Finset α) : S ∈ A ↔
      s ≤ 2*S.card ∧ S.card ≤ s ∧ ∃ C, G.Covers S C ∧ C.card + 2*S.card ≤ 2*s+2 := by
    simp [A]
  have hseed : (s+1)/2 ≤ (univ : Finset α).card := by rw [card_univ]; omega
  obtain ⟨T, _, hT⟩ := exists_subset_card_eq hseed
  have hinit : T ∈ A := by
    refine (hA T).mpr ⟨by omega, by omega, _, G.initial_cover T, ?_⟩
    have := card_biUnion_le_card_mul T G.W 2 (fun u _ => G.witness_card u)
    omega
  obtain ⟨S, hS, hmax⟩ := A.exists_max_image card ⟨T, hinit⟩
  obtain ⟨hl, hu, C, hC, hsize⟩ := (hA S).mp hS
  refine ⟨S, hl, hu, ?_⟩
  by_contra! h
  have hlt : S.card < s := by
    by_contra hn
    exact h.not_ge (G.cover_bound hC (by omega))
  obtain ⟨y, hy, D, hD, hdrop⟩ := G.extend_cover hC h
  have hcard := card_insert_of_notMem hy
  have hnext : insert y S ∈ A :=
    (hA _).mpr ⟨by omega, by omega, D, hD, by omega⟩
  have := hmax _ hnext
  omega

/-- A lower expansion estimate for all nonempty sets at scale `s` forces
this upper bound on its normalized numerical parameter. -/
theorem expansion_cap {δ ξ : ℝ} (hs : 1 ≤ s) (hα : s ≤ Fintype.card α)
    (hΔ : 0 < Δ) (hδ : 0 ≤ δ)
    (hexp : ∀ S : Finset α, 1 ≤ S.card → S.card ≤ s →
      δ * S.card - ξ ≤ ((G.boundary S).card : ℝ)) :
    (δ*s - 2*ξ) / (2*Δ) ≤ 2*(m:ℝ)+1 := by
  obtain ⟨S, hl, hu, hB⟩ := G.cap hs hα
  have he := hexp S (by omega) hu
  have hl' : (s:ℝ) ≤ 2*S.card := by exact_mod_cast hl
  have hB' : ((G.boundary S).card : ℝ) ≤ (2*(m:ℝ)+1)*Δ := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  linarith only [he, hB', mul_le_mul_of_nonneg_left hl' hδ]

end Incidence
end Ramsey.Boundary
