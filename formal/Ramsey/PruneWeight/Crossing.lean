module
public import Ramsey.PruneWeight.Toggle

/-! # Intervals on the matching boundary -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneWeight
open Signed Prune

variable {r t : ℕ} {e a : Edge r} {G M N U : Finset (Edge r)}

/-- Pull an interval back through a one-edge flip. At the flipped
coordinate absence from the upper endpoint forces presence, and
presence in the lower endpoint forces absence. -/
def required (e : Edge r) (N U : Finset (Edge r)) :=
  N.erase e ∪ ({e} : Finset _).filter (fun a => a ∉ U)

def permitted (e : Edge r) (N U : Finset (Edge r)) :=
  insert e U \ ({e} : Finset _).filter (fun a => a ∈ N)

theorem required_self : e ∈ required e N U ↔ e ∉ U := by simp [required]

theorem permitted_self : e ∈ permitted e N U ↔ e ∉ N := by simp [permitted]

theorem required_other (ha : a ≠ e) : a ∈ required e N U ↔ a ∈ N := by
  simp [required,ha]

theorem permitted_other (ha : a ≠ e) : a ∈ permitted e N U ↔ a ∈ U := by
  simp [permitted,ha]

theorem switched_interval :
    N ⊆ switch e G ∧ switch e G ⊆ U ↔ required e N U ⊆ G ∧ G ⊆ permitted e N U := by
  constructor
  · rintro ⟨hn,hu⟩
    constructor
    · intro a ha
      by_cases he : a = e
      · subst a
        exact by_contra fun hh => required_self.mp ha (hu (switch_self.mpr hh))
      · exact (switch_other he).mp (hn ((required_other he).mp ha))
    · intro a ha
      by_cases he : a = e
      · subst a
        exact permitted_self.mpr fun hh => switch_self.mp (hn hh) ha
      · exact (permitted_other he).mpr (hu ((switch_other he).mpr ha))
  · rintro ⟨hn,hu⟩
    constructor
    · intro a ha
      by_cases he : a = e
      · subst a
        exact switch_self.mpr fun hh => permitted_self.mp (hu hh) ha
      · exact (switch_other he).mpr (hn ((required_other he).mpr ha))
    · intro a ha
      by_cases he : a = e
      · subst a
        exact by_contra fun hh => switch_self.mp ha (hn (required_self.mpr hh))
      · exact (permitted_other he).mp (hu ((switch_other he).mp ha))

def lower (e : Edge r) (M N : Finset (Edge r)) :=
  M ∪ required e N (allowed N)

def upper (e : Edge r) (M N : Finset (Edge r)) :=
  allowed M ∩ permitted e N (allowed N)

def matchPair (e : Edge r) (G : Finset (Edge r)) := (matching G,matching (switch e G))

theorem pair_iff (he : e ∈ edges r) (hm : Packing M) (hn : Packing N) :
    G ⊆ edges r ∧ matchPair e G = (M,N) ↔
      G ∈ Finset.Icc (lower e M N) (upper e M N) := by
  rw [matchPair,Prod.mk.injEq,mem_interval,lower,upper,union_subset_iff,subset_inter_iff]
  constructor
  · rintro ⟨hs,h₁,h₂⟩
    obtain ⟨hlo,hhi⟩ := (matching_interval hm).mp ⟨hs,h₁⟩
    obtain ⟨hlo',hhi'⟩ := switched_interval.mp
      ((matching_interval hn).mp ⟨switch_sub he hs,h₂⟩)
    exact ⟨⟨hlo,hlo'⟩,hhi,hhi'⟩
  · rintro ⟨⟨hlo,hlo'⟩,hhi,hhi'⟩
    obtain ⟨hs,h₁⟩ := (matching_interval hm).mpr ⟨hlo,hhi⟩
    have h₂ := (matching_interval hn).mpr (switched_interval.mpr ⟨hlo',hhi'⟩)
    exact ⟨hs,h₁,h₂.2⟩

theorem boundary_interval (he : e ∈ edges r) (hm : Packing M) (hn : Packing N)
    (hmt : M.card ≤ t) (hnt : t < N.card) :
    ((boundary t e).filter fun G => matchPair e G = (M,N)) =
      Finset.Icc (lower e M N) (upper e M N) := by
  ext G
  rw [mem_filter,mem_boundary he,← pair_iff he hm hn]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hs,h⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact ⟨⟨hs,by rw [h₁]; exact hmt,by rw [h₂]; exact hnt⟩,h⟩

/-- For a packing with every member meeting C, pick one vertex in C
per member. Distinct edges get distinct representatives. -/
theorem packing_card {C : Finset (Fin r)} (hp : Packing N)
    (hc : ∀ a ∈ N, a.1 ∈ C ∨ a.2 ∈ C) : N.card ≤ C.card := by
  have hv (a : N) : ∃ i : C, Touch i.val a.val := by
    rcases hc _ a.property with h|h
    · exact ⟨⟨_,h⟩,.inl rfl⟩
    · exact ⟨⟨_,h⟩,.inr rfl⟩
  choose v hv using hv
  have hi : Injective v := by
    intro a b hab
    by_contra hn
    have hne : a.val ≠ b.val := fun he => hn (Subtype.ext he)
    exact hp _ a.property _ b.property hne _ (hv a) (by rw [hab]; exact hv b)
  exact card_le_card_of_injective hi

theorem switched_size (e : Edge r) (G : Finset (Edge r)) :
    (matching (switch e G)).card ≤ 2 * (matching G).card + 1 := by
  let N := matching (switch e G)
  have hn : Packing N := (greedy _).pack
  have hp : Packing (N.erase e) := fun a ha b hb =>
    hn a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  have hc : (N.erase e).card ≤ (center (matching G)).card := by
    apply packing_card hp
    intro a ha
    obtain ⟨ha',hn'⟩ := mem_erase.mp ha
    exact (greedy G).covering.cover a ((switch_other ha').mp ((greedy _).sub hn'))
  have hle := hc.trans (center_card _)
  have hcard : N.card ≤ (N.erase e).card + 1 :=
    (card_le_card (show N ⊆ insert e (N.erase e) from fun a ha =>
      mem_insert.mpr (or_iff_not_imp_left.mpr (fun h => mem_erase.mpr ⟨h,ha⟩)))).trans
      (card_insert_le _ _)
  exact hcard.trans (Nat.add_le_add_right hle _)

theorem boundary_mass {n : ℕ} {ω : Bits r n} {f : Side r n → ℝ}
    (hf : Low ω t f) (ht : 8 ≤ t) (he : e ∈ edges r)
    (hne : ((boundary t e).filter fun G => matchPair e G = (M,N)).Nonempty) :
    |mass ω f ((boundary t e).filter fun G => matchPair e G = (M,N))| ≤
      (1/2:ℝ)^(24*t^2) := by
  obtain ⟨G,hG⟩ := hne
  obtain ⟨hb,hpair⟩ := mem_filter.mp hG
  obtain ⟨hs,hm,hn⟩ := (mem_boundary he).mp hb
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hpair
  have hmp := (matching_eq.mp h₁).pack
  have hnp := (matching_eq.mp h₂).pack
  have hsize := switched_size e G
  rw [h₁] at hm
  rw [h₂] at hn
  rw [h₁,h₂] at hsize
  have ht' : t ≤ 2*M.card := by omega
  have hm' : 1 ≤ M.card := by omega
  obtain ⟨hl,hu⟩ := mem_interval.mp ((pair_iff he hmp hnp).mp ⟨hs,hpair⟩)
  rw [boundary_interval he hmp hnp hm hn]
  refine (low_interval hf hmp hm' hm (P:=lower e M N) subset_union_left
    (hl.trans hu) inter_subset_left).trans ?_
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  nlinarith [Nat.mul_le_mul_left t ht']

end Ramsey.PruneWeight
