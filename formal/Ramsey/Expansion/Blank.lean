module
public import Ramsey.Expansion.Greedy

/-! # Resetting one hole in the greedy normal form -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

variable {P H F : Type} [Field F]

def setHole (h : H) (d : Option P) : Func P H F →ₗ[F] Func P H F where
  toFun f y := f (update y h d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem setHole_apply (h : H) (d : Option P) (f : Func P H F) (y : Holes P H) :
    setHole h d f y = f (update y h d) := rfl

theorem Uses.setHole {f : Func P H F} {S : Finset H} (hf : Uses S f)
    {h : H} (hh : h ∉ S) (d : Option P) : setHole h d f = f :=
  funext fun y => hf.outside hh y d

variable [Fintype H]

theorem holes_update (u : Holes P H) (h : H) :
    holes (update u h none) = (holes u).erase h := by
  ext i
  by_cases e : i = h
  · subst i
    simp
  · simp [e]

theorem mon_setHole_zero {u : Holes P H} {h : H} {d : Option P}
    (hh : h ∈ holes u) (hd : d ≠ u h) : setHole h d (mon F u) = 0 := by
  funext y
  apply ite_eq_right
  intro he
  exact hd ((update_self h d y).symm.trans (he h hh))

theorem mon_setHole_erase (u : Holes P H) (h : H) :
    setHole h (u h) (mon F u) = mon F (update u h none) := by
  funext y
  rw [setHole_apply, mon, mon, holes_update]
  have he : (∀ i ∈ holes u, update y h (u h) i = u i) ↔
      (∀ i ∈ (holes u).erase h, y i = update u h none i) := by
    constructor
    · intro ha i hi
      obtain ⟨hn,hm⟩ := mem_erase.mp hi
      simpa [hn] using ha i hm
    · intro ha i hi
      by_cases e : i = h
      · subst i
        simp
      · simpa [e] using ha i (mem_erase.mpr ⟨e,hi⟩)
  simp only [he]

variable [Fintype P]

theorem setHole_earlier (h : H) (d : Option P) {u : Holes P H} {f : Func P H F}
    (hf : f ∈ earlier F u) : setHole h d f ∈ earlier F u := by
  refine Submodule.span_induction (p := fun g _ => setHole h d g ∈ earlier F u)
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _) ?_ ?_ hf
  · rintro _ ⟨v,hv,rfl⟩
    by_cases hh : h ∈ holes v
    · by_cases hd : d = v h
      · rw [hd,mon_setHole_erase]
        have hlt : (holes (update v h none)).card < (holes v).card := by
          rw [holes_update]
          exact card_erase_lt_of_mem hh
        exact Submodule.subset_span ⟨_,(number_lt hlt).trans hv,rfl⟩
      · rw [mon_setHole_zero hh hd]
        exact Submodule.zero_mem _
    · rw [(mon_uses v).setHole hh]
      exact Submodule.subset_span ⟨_,hv,rfl⟩
  · intro g k _ _ hg hk
    rw [map_add]
    exact Submodule.add_mem _ hg hk
  · intro a g _ hg
    rw [map_smul]
    exact Submodule.smul_mem _ _ hg

/-- If resetting a hole sends one vanishing space into another, it sends
all relations on earlier monomials into relations on earlier monomials. -/
theorem Standard.transfer {K L : Submodule F (Func P H F)} {u : Holes P H}
    (hu : Standard K u) {h : H} (hh : h ∉ holes u) {d : Option P}
    (hLK : ∀ f ∈ L, setHole h d f ∈ K) : Standard L u := by
  intro hbad
  obtain ⟨f,hf,g,hg,he⟩ := Submodule.mem_sup.mp hbad
  have he' := congrArg (setHole h d) he
  rw [map_add, (mon_uses u).setHole hh] at he'
  exact hu (Submodule.mem_sup.mpr ⟨_,hLK f hf,_,setHole_earlier h d hg,he'⟩)

theorem setHole_chosen {K L : Submodule F (Func P H F)} {h : H} {d : Option P}
    (hLK : ∀ f ∈ L, setHole h d f ∈ K)
    {f : Func P H F} (hf : f ∈ chosen K) : setHole h none f ∈ chosen L := by
  refine Submodule.span_induction (p := fun g _ => setHole h none g ∈ chosen L)
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _) ?_ ?_ hf
  · rintro _ ⟨u,rfl⟩
    by_cases hh : h ∈ holes u.val
    · rw [mon_setHole_zero hh (mem_holes.mp hh).symm]
      exact Submodule.zero_mem _
    · rw [(mon_uses u.val).setHole hh]
      exact chosen_mem (u.property.transfer hh hLK)
  · intro g k _ _ hg hk
    rw [map_add]
    exact Submodule.add_mem _ hg hk
  · intro a g _ hg
    rw [map_smul]
    exact Submodule.smul_mem _ _ hg

theorem normal_blank {K : Submodule F (Func P H F)} {h : H}
    (hK : ∀ f ∈ K, setHole h none f ∈ K)
    {f : Func P H F} (hf : setHole h none f = f) :
    setHole h none (normal K f) = normal K f := by
  have hk := hK _ (sub_normal K f)
  rw [map_sub,hf] at hk
  exact (normal_unique hk (setHole_chosen hK (normal_mem K f))).symm

/-- Deletion principle. A condition that can be met by filling a fresh
hole does not change the normal form of a function avoiding that hole. -/
theorem normal_transfer {K L : Submodule F (Func P H F)} {h : H} {d : Option P}
    (hKL : K ≤ L) (hLK : ∀ f ∈ L, setHole h d f ∈ K)
    (hK : ∀ f ∈ K, setHole h none f ∈ K)
    {f : Func P H F} (hf : setHole h none f = f) :
    normal L f = normal K f := by
  have hchosen := setHole_chosen hLK (normal_mem K f)
  rw [normal_blank hK hf] at hchosen
  exact normal_unique (hKL (sub_normal K f)) hchosen

end Ramsey.Expansion
