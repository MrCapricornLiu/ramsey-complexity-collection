module
public import Ramsey.Expansion.BoardGoal

/-! # Functions and the monomial basis on assignments of holes -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

variable {P H D V F : Type} [Field F]

/-- Each hole is empty or names a single pigeon. Entries at non-neighbours
do not affect satisfaction, but they are allowed in the full function space. -/
abbrev Holes (P H : Type) := H → Option P
abbrev Func (P H F : Type) := Holes P H → F

def Uses (S : Finset H) (f : (H → D) → V) : Prop :=
  ∀ x y, (∀ h ∈ S, x h = y h) → f x = f y

theorem Uses.mono {S T : Finset H} {f : (H → D) → V} (hf : Uses S f) (h : S ⊆ T) :
    Uses T f :=
  fun x y e => hf x y fun i hi => e i (h hi)

theorem Uses.mul {S T : Finset H} {f g : (H → D) → F}
    (hf : Uses S f) (hg : Uses T g) : Uses (S ∪ T) (f * g) :=
  fun x y e => congrArg₂ (· * ·) (hf x y (fun i hi => e i (mem_union_left _ hi)))
    (hg x y (fun i hi => e i (mem_union_right _ hi)))

theorem Uses.const (S : Finset H) (v : V) : Uses S (fun _ : H → D => v) :=
  fun _ _ _ => rfl

theorem Uses.outside {S : Finset H} {f : (H → D) → V} (hf : Uses S f)
    {h : H} (hh : h ∉ S) (x : H → D) (d : D) :
    f (update x h d) = f x :=
  hf _ _ (fun _ hi => update_of_ne (ne_of_mem_of_not_mem hi hh) _ _)

variable [Fintype H]

def holes (u : Holes P H) : Finset H := univ.filter fun h => u h ≠ none

@[simp] theorem mem_holes {u : Holes P H} {h : H} : h ∈ holes u ↔ u h ≠ none := by
  simp [holes]

@[simp] theorem not_mem_holes {u : Holes P H} {h : H} : h ∉ holes u ↔ u h = none := by
  simp

def mon (F : Type) [Field F] (u : Holes P H) : Func P H F :=
  fun y => if ∀ h ∈ holes u, y h = u h then 1 else 0

@[simp] theorem mon_self (u : Holes P H) : mon F u u = 1 := by simp [mon]

theorem mon_uses (u : Holes P H) : Uses (holes u) (mon F u) := by
  intro x y e
  unfold mon
  have he : (∀ h ∈ holes u, x h = u h) ↔ (∀ h ∈ holes u, y h = u h) :=
    forall_congr' fun h => imp_congr_right fun hh => by rw [e h hh]
  simp only [he]

theorem holes_order {u v : Holes P H} (h : ∀ i ∈ holes u, v i = u i)
    (hc : (holes v).card ≤ (holes u).card) : u = v := by
  have hsub : holes u ⊆ holes v := by
    intro i hi
    exact mem_holes.mpr (by rw [h i hi]; exact mem_holes.mp hi)
  have he := eq_of_subset_of_card_le hsub hc
  funext i
  by_cases hi : i ∈ holes u
  · exact (h i hi).symm
  · have hv : i ∉ holes v := he ▸ hi
    exact (not_mem_holes.mp hi).trans (not_mem_holes.mp hv).symm

theorem mon_triangular {u v : Holes P H}
    (hc : (holes v).card ≤ (holes u).card) (hn : u ≠ v) : mon F u v = 0 :=
  ite_eq_right (fun he => hn (holes_order he hc))

variable [Fintype P]

theorem mon_independent (P H F : Type) [Fintype P] [Fintype H] [Field F] :
    LinearIndependent F (mon F (P := P) (H := H)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha u
  by_contra hu
  let T := univ.filter fun v => a v ≠ 0
  have ht : T.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image T (fun v => (holes v).card) ht
  have he := congrFun ha v
  rw [Finset.sum_apply, Fintype.sum_eq_single v] at he
  · rw [Pi.smul_apply, mon_self, smul_eq_mul, mul_one] at he
    exact (mem_filter.mp hv).2 he
  · intro w hw
    by_cases hz : a w = 0
    · rw [hz, zero_smul]
      rfl
    · have ht := hmin w (mem_filter.mpr ⟨mem_univ _,hz⟩)
      rw [Pi.smul_apply, mon_triangular ht hw, smul_zero]

theorem mon_top : Submodule.span F (Set.range (mon F (P := P) (H := H))) = ⊤ :=
  (mon_independent P H F).span_eq_top_of_card_eq_finrank (Module.finrank_pi F).symm

def monBasis (P H F : Type) [Fintype P] [Fintype H] [Field F] :
    Module.Basis (Holes P H) F (Func P H F) :=
  Module.Basis.mk (mon_independent P H F) mon_top.ge

@[simp] theorem monBasis_apply (u : Holes P H) : monBasis P H F u = mon F u := by
  rw [monBasis, Module.Basis.coe_mk]

def clip (S : Finset H) (y : Holes P H) : Holes P H :=
  fun h => if h ∈ S then y h else none

omit [Fintype P] in
theorem mon_clip (u : Holes P H) (S : Finset H) :
    mon F u ∘ clip S = if holes u ⊆ S then mon F u else 0 := by
  split_ifs with hs
  · funext y
    exact mon_uses u _ _ fun h hh => by simp [clip, hs hh]
  · obtain ⟨h,hh,hn⟩ := Finset.not_subset.mp hs
    funext y
    apply ite_eq_right
    intro he
    have hv := he h hh
    rw [clip, ite_eq_right hn] at hv
    exact (mem_holes.mp hh) hv.symm

def attached (P F : Type) [Field F] (S : Finset H) : Submodule F (Func P H F) :=
  Submodule.span F {f | ∃ u, holes u ⊆ S ∧ f = mon F u}

theorem Uses.in_attached {S : Finset H} {f : Func P H F} (hf : Uses S f) :
    f ∈ attached P F S := by
  have he : f ∘ clip S = f := by
    funext y
    exact hf _ _ fun h hh => by simp [clip, hh]
  rw [← he]
  have ht : f ∈ Submodule.span F (Set.range (mon F (P := P) (H := H))) := by
    rw [mon_top]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun g _ => g ∘ clip S ∈ attached P F S)
    ?_ (Submodule.zero_mem _) ?_ ?_ ht
  · rintro _ ⟨u,rfl⟩
    rw [mon_clip]
    split_ifs with hs
    · exact Submodule.subset_span ⟨u,hs,rfl⟩
    · exact Submodule.zero_mem _
  · exact fun _ _ _ _ hg hk => Submodule.add_mem _ hg hk
  · exact fun c _ _ hg => Submodule.smul_mem _ c hg

omit [Fintype P] [Field F] in
theorem Uses.of_blank {S : Finset H} {f : Func P H F}
    (hb : ∀ h ∉ S, ∀ y, f (update y h none) = f y) : Uses S f := by
  have he (T : Finset H) (ht : ∀ h ∈ T, h ∉ S) :
      ∀ x y, (∀ h ∉ T, x h = y h) → f x = f y := by
    induction T using Finset.induction_on with
    | empty =>
      intro x y e
      exact congrArg f (funext fun h => e h (notMem_empty _))
    | @insert h T hh ih =>
      intro x y e
      have hn := ht h (mem_insert_self _ _)
      rw [← hb h hn x, ← hb h hn y]
      apply ih (fun i hi => ht i (mem_insert_of_mem hi))
      intro i hi
      by_cases eq : i = h
      · subst i
        simp
      · rw [update_of_ne eq, update_of_ne eq]
        exact e i (by simp [eq, hi])
  intro x y e
  apply he (univ \ S) (fun _ hi => (mem_sdiff.mp hi).2)
  intro h hh
  exact e h (by simpa using hh)

end Ramsey.Expansion
