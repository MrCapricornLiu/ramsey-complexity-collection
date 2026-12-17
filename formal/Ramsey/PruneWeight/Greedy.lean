module
public import Ramsey.Prune.Weights

/-! # Greedy packing classes of binary edge sets -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneWeight
open Signed Prune

variable {r : ℕ} {M N G : Finset (Edge r)} {e : Edge r}

/-- We only need a fixed linear order with distinct keys. -/
def key (e : Edge r) := finProdFinEquiv e

theorem key_injective : Injective (@key r) := finProdFinEquiv.injective

def Blocked (M : Finset (Edge r)) (e : Edge r) :=
  ∃ d ∈ M, key d < key e ∧ ∃ i, Touch i d ∧ Touch i e

structure Greedy (G M : Finset (Edge r)) : Prop where
  pack : Packing M
  sub : M ⊆ G
  step : ∀ e ∈ G, e ∈ M ∨ Blocked M e

theorem Blocked.mono (h : Blocked M e) (hs : M ⊆ N) : Blocked N e := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hs hd,h⟩

theorem Blocked.cover (h : Blocked M e) : e.1 ∈ center M ∨ e.2 ∈ center M := by
  obtain ⟨d,hd,_,i,hi,he⟩ := h
  have hm := mem_center.mpr ⟨d,hd,hi⟩
  rcases he with rfl|rfl
  · exact .inl hm
  · exact .inr hm

theorem Greedy.covering (h : Greedy G M) : Covering M G := by
  refine ⟨h.sub,h.pack,?_⟩
  intro e he
  rcases h.step _ he with h'|h'
  · exact .inl (mem_center.mpr ⟨e,h',.inl rfl⟩)
  · exact h'.cover

theorem Greedy.insert_last (h : Greedy G M) (he : ∀ d ∈ G, key d < key e)
    (hb : ¬Blocked M e) : Greedy (insert e G) (insert e M) := by
  have hd (d : Edge r) (hm : d ∈ M) (i : Fin r) (hi : Touch i d) (hi' : Touch i e) : False :=
    hb ⟨d,hm,he d (h.sub hm),i,hi,hi'⟩
  refine ⟨?_,insert_subset_insert _ h.sub,?_⟩
  · intro a ha b hb' hn i hi hi'
    rcases mem_insert.mp ha with rfl|haM <;> rcases mem_insert.mp hb' with rfl|hbM
    · exact hn rfl
    · exact hd _ hbM _ hi' hi
    · exact hd _ haM _ hi hi'
    · exact h.pack _ haM _ hbM hn _ hi hi'
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact .inl (mem_insert_self _ _)
    · exact (h.step a ha).imp (fun hh => mem_insert_of_mem hh)
        (fun hh => hh.mono (subset_insert _ _))

theorem exists_greedy (G : Finset (Edge r)) : ∃ M, Greedy G M := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,by constructor <;> simp [Packing]⟩
    obtain ⟨e,he,hle⟩ := G.exists_max_image key hne
    obtain ⟨M,hM⟩ := ih _ (erase_ssubset he)
    by_cases hb : Blocked M e
    · refine ⟨M,hM.pack,hM.sub.trans (erase_subset _ _),?_⟩
      intro a ha
      by_cases ha' : a = e
      · exact .inr (ha'.symm ▸ hb)
      · exact hM.step _ (mem_erase.mpr ⟨ha',ha⟩)
    · have hmax : ∀ d ∈ G.erase e, key d < key e := by
        intro d hd
        obtain ⟨hn,hd'⟩ := mem_erase.mp hd
        exact lt_of_le_of_ne (hle d hd') (fun eq => hn (key_injective eq))
      exact ⟨_,(insert_erase he) ▸ hM.insert_last hmax hb⟩

theorem Greedy.earlier (hm : Greedy G M) (hn : Greedy G N) (he : e ∈ M) (hne : e ∉ N) :
    ∃ d ∈ N, d ∉ M ∧ key d < key e := by
  obtain ⟨d,hd,hlt,i,hi,hi'⟩ := (hn.step e (hm.sub he)).resolve_left hne
  exact ⟨d,hd,fun hd' => hm.pack d hd' e he (fun h => hlt.ne (congrArg key h)) i hi hi',hlt⟩

theorem Greedy.unique (hm : Greedy G M) (hn : Greedy G N) : M = N := by
  by_contra h
  have hne : (symmDiff M N).Nonempty := by
    by_contra h'
    apply h
    ext e
    constructor
    · intro he
      exact by_contra fun ht => h' ⟨e,mem_symmDiff.mpr (.inl ⟨he,ht⟩)⟩
    · intro he
      exact by_contra fun ht => h' ⟨e,mem_symmDiff.mpr (.inr ⟨he,ht⟩)⟩
  obtain ⟨e,he,hmin⟩ := exists_min_image _ key hne
  rcases mem_symmDiff.mp he with ⟨he,hne⟩|⟨he,hne⟩
  · obtain ⟨d,hd,hd',hlt⟩ := hm.earlier hn he hne
    exact hlt.not_ge (hmin d (mem_symmDiff.mpr (.inr ⟨hd,hd'⟩)))
  · obtain ⟨d,hd,hd',hlt⟩ := hn.earlier hm he hne
    exact hlt.not_ge (hmin d (mem_symmDiff.mpr (.inl ⟨hd,hd'⟩)))

def matching (G : Finset (Edge r)) := Classical.choose (exists_greedy G)

theorem greedy (G : Finset (Edge r)) : Greedy G (matching G) :=
  Classical.choose_spec (exists_greedy G)

theorem matching_eq : matching G = M ↔ Greedy G M :=
  ⟨fun h => h ▸ greedy G,(greedy G).unique⟩

/-- Upper endpoint of the interval corresponding to a packing. -/
def allowed (M : Finset (Edge r)) := (edges r).filter fun e => e ∈ M ∨ Blocked M e

theorem allowed_sub (M : Finset (Edge r)) : allowed M ⊆ edges r := filter_subset _ _

theorem matching_interval (hp : Packing M) :
    G ⊆ edges r ∧ matching G = M ↔ M ⊆ G ∧ G ⊆ allowed M := by
  rw [matching_eq]
  constructor
  · rintro ⟨hs,hg⟩
    exact ⟨hg.sub,fun e he => mem_filter.mpr ⟨hs he,hg.step e he⟩⟩
  · rintro ⟨hs,hu⟩
    exact ⟨hu.trans (allowed_sub _),hp,hs,fun _ he => (mem_filter.mp (hu he)).2⟩

theorem matching_empty (G : Finset (Edge r)) : matching G = ∅ ↔ G = ∅ := by
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hm := (greedy G).covering.nonempty ⟨e,he⟩
    rw [h] at hm
    exact not_nonempty_empty hm
  · rintro rfl
    exact subset_empty.mp (greedy _).sub

end Ramsey.PruneWeight
