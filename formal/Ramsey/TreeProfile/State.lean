module
public import Ramsey.TreeProfile.Goal

/-! # Partial injections and still possible answers -/

@[expose] public section
noncomputable section
open Function Finset Filter BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical BigOperators

namespace Ramsey.TreeProfile

variable {m h : ℕ}

abbrev Hole (h : ℕ) := Fin (3*h)

/-- Committed rows have distinct values. An uncommitted row remembers
the questions already declined while their values were available. -/
structure State (m h : ℕ) where
  used : Finset (Position m)
  assigned : Position m → Hole h
  denied : Position m → Finset (Hole h)
  distinct : Set.InjOn assigned used
  room : ∀ i ∉ used, (denied i).card < h

def start (m : ℕ) (hh : 0 < h) : State m h where
  used := ∅
  assigned := fun _ => ⟨0,by omega⟩
  denied := fun _ => ∅
  distinct := by simp
  room := by simpa using (show ∀ _i : Position m, 0 < h from fun _ => hh)

def State.occupied (s : State m h) : Finset (Hole h) := s.used.image s.assigned

def State.available (s : State m h) (i : Position m) : Finset (Hole h) :=
  if i ∈ s.used then {s.assigned i} else univ \ (s.occupied ∪ s.denied i)

def State.valid (s : State m h) (v : Position m → Hole h) : Prop :=
  ∀ i, v i ∈ s.available i

theorem State.fixed {s : State m h} {i : Position m} (hi : i ∈ s.used) (q : Hole h) :
    q ∈ s.available i ↔ q = s.assigned i := by simp [available,hi]

theorem State.free {s : State m h} {i : Position m} (hi : i ∉ s.used) (q : Hole h) :
    q ∈ s.available i ↔ q ∉ s.occupied ∧ q ∉ s.denied i := by
  simp [available,hi]

variable {s : State m h} {i j : Position m} {q : Hole h}

theorem State.room_two (hs : s.used.card < h) (hi : i ∉ s.used) :
    1 < (s.available i).card := by
  rw [available,ite_eq_right hi,card_sdiff_of_subset (subset_univ _),card_univ]
  have ho : s.occupied.card ≤ s.used.card := card_image_le
  have hu := card_union_le s.occupied (s.denied i)
  have hd := s.room i hi
  rw [show Fintype.card (Hole h) = 3*h by simp [Hole]]
  omega

theorem State.completion (hs : s.used.card < h) : ∃ v, s.valid v := by
  have hex (i) : ∃ q, q ∈ s.available i := by
    by_cases hi : i ∈ s.used
    · exact ⟨_,(State.fixed hi _).mpr rfl⟩
    · exact card_pos.mp (Nat.zero_lt_of_lt (State.room_two hs hi))
  choose v hv using hex
  exact ⟨v,hv⟩

theorem State.modify {v : Position m → Hole h} (hv : s.valid v)
    (hq : q ∈ s.available i) : s.valid (update v i q) := by
  intro j
  by_cases hj : j = i
  · subst j
    rwa [update_self]
  · rw [update_of_ne hj]
    exact hv j

/-- Any two rows can still be separated before h commitments. -/
theorem State.separate (hs : s.used.card < h) (hij : i ≠ j) :
    ∃ v, s.valid v ∧ v i ≠ v j := by
  obtain ⟨v,hv⟩ := State.completion hs
  by_cases hi : i ∈ s.used
  · by_cases hj : j ∈ s.used
    · refine ⟨v,hv,?_⟩
      rw [(State.fixed hi _).mp (hv i),(State.fixed hj _).mp (hv j)]
      exact fun e => hij (s.distinct hi hj e)
    · obtain ⟨q,hq,hne⟩ := exists_mem_ne (State.room_two hs hj) (v i)
      exact ⟨_,State.modify hv hq,by rw [update_self,update_of_ne hij]; exact hne.symm⟩
  · obtain ⟨q,hq,hne⟩ := exists_mem_ne (State.room_two hs hi) (v j)
    exact ⟨_,State.modify hv hq,by rw [update_self,update_of_ne hij.symm]; exact hne⟩

def State.commit (hi : i ∉ s.used) (hq : q ∈ s.available i) : State m h where
  used := insert i s.used
  assigned := update s.assigned i q
  denied := s.denied
  distinct := by
    rw [coe_insert,Set.injOn_insert (show i ∉ (s.used : Set _) from hi)]
    constructor
    · intro a ha b hb e
      rw [update_of_ne (ne_of_mem_of_not_mem ha hi),
        update_of_ne (ne_of_mem_of_not_mem hb hi)] at e
      exact s.distinct ha hb e
    · rintro ⟨a,ha,e⟩
      rw [update_of_ne (ne_of_mem_of_not_mem ha hi),update_self] at e
      exact ((State.free hi q).mp hq).1 (mem_image.mpr ⟨_,ha,e⟩)
  room := fun j hj => s.room j (fun h => hj (mem_insert_of_mem h))

def State.decline (hi : i ∉ s.used) (hq : q ∈ s.available i)
    (hr : (s.denied i).card + 1 < h) : State m h where
  used := s.used
  assigned := s.assigned
  denied := update s.denied i (insert q (s.denied i))
  distinct := s.distinct
  room := by
    intro j hj
    by_cases he : j = i
    · subst j
      rw [update_self,card_insert_of_notMem ((State.free hi q).mp hq).2]
      exact hr
    · rw [update_of_ne he]
      exact s.room j hj

theorem State.commit_occupied (hi : i ∉ s.used) (hq : q ∈ s.available i) :
    s.occupied ⊆ (State.commit hi hq).occupied := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨j,mem_insert_of_mem hj,update_of_ne (ne_of_mem_of_not_mem hj hi) _ _⟩

theorem State.commit_valid (hi : i ∉ s.used) (hq : q ∈ s.available i)
    {v : Position m → Hole h} (hv : (State.commit hi hq).valid v) :
    s.valid v ∧ v i = q := by
  have he : v i = q := by
    have hm : i ∈ (State.commit hi hq).used := mem_insert_self _ _
    exact ((State.fixed hm _).mp (hv i)).trans (update_self _ _ _)
  refine ⟨?_,he⟩
  intro j
  by_cases hji : j = i
  · subst j
    exact he.symm ▸ hq
  by_cases hj : j ∈ s.used
  · have hm : j ∈ (State.commit hi hq).used := mem_insert_of_mem hj
    exact (State.fixed hj _).mpr (((State.fixed hm _).mp (hv j)).trans
      (update_of_ne hji _ _))
  · have hn : j ∉ (State.commit hi hq).used := fun h =>
      (mem_insert.mp h).elim hji hj
    obtain ⟨ho,hd⟩ := (State.free hn _).mp (hv j)
    exact (State.free hj _).mpr ⟨fun h => ho (State.commit_occupied hi hq h),hd⟩

theorem State.decline_valid (hi : i ∉ s.used) (hq : q ∈ s.available i)
    (hr : (s.denied i).card + 1 < h) {v : Position m → Hole h}
    (hv : (State.decline hi hq hr).valid v) :
    s.valid v ∧ v i ≠ q := by
  have hn : i ∉ (State.decline hi hq hr).used := hi
  obtain ⟨ho,hd⟩ := (State.free hn _).mp (hv i)
  change v i ∉ update s.denied i (insert q (s.denied i)) i at hd
  rw [update_self,mem_insert,not_or] at hd
  refine ⟨?_,hd.1⟩
  intro j
  by_cases hj : j = i
  · subst j
    exact (State.free hi _).mpr ⟨ho,hd.2⟩
  · simpa [State.available,State.decline,State.occupied,hj] using hv j

end Ramsey.TreeProfile
