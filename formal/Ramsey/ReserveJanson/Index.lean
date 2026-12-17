module
public import Ramsey.ReserveJanson.MinimumGoal

/-! # Original indexed clauses as tests on a selector and a tuple -/

@[expose] public section
noncomputable section
open Finset Function BinaryRamsey
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {m n : ℕ} {g h : RG m}

def AtIndex (g : RG m) (c : Bool) (x : Position m → Vertex m) (t : ClauseIndex m) : Prop :=
  x t.1.val.1 = t.2.1 ∧ x t.1.val.2 = t.2.2 ∧
    (t.2.1 = t.2.2 ∨ edge g t.2.1 t.2.2 ≠ c)

def AllAssignments (g : RG m) (U : Finset (ClauseIndex m)) : Prop :=
  ∀ c : Bool, ∀ x : Position m → Vertex m, ∃ t ∈ U, AtIndex g c x t

theorem in_core_iff : n ∈ Core.coreSizes (Core.signed g) ↔
    ∃ U : Finset (ClauseIndex m), U.card = n ∧ AllAssignments g U := by
  constructor
  · rintro ⟨U, hu, h⟩
    refine ⟨U, hu, ?_⟩
    intro c x
    let a : Assignment m := fun z => z.elim c (fun p => x p.1 p.2)
    by_contra! hh
    apply h
    refine ⟨a, fun t ht => (Core.signed_clause g t a).mpr ?_⟩
    by_contra ha
    exact hh t ht ((sat_clause g a _ _ _ _).mp ha)
  · rintro ⟨U, hu, h⟩
    refine ⟨U, hu, ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨t, ht, hbad⟩ := h (a none) (fun i b => a (some (i,b)))
    exact (sat_clause g a _ _ _ _).mpr hbad ((Core.signed_clause g t a).mp (ha _ ht))

theorem core_unsat (hn : n ∈ Core.coreSizes (Core.signed g)) : Unsat (simple g) := by
  obtain ⟨U, _, h⟩ := hn
  rintro ⟨a, ha⟩
  apply h
  refine ⟨a, fun t _ => (Core.signed_clause g t a).mpr ?_⟩
  exact ha _ ⟨_, _, t.1.property, _, _, rfl⟩

theorem core_transport (σ : Equiv.Perm (Vertex m))
    (he : ∀ u v, edge h u v = edge g (σ u) (σ v)) :
    Core.coreSizes (Core.signed h) ⊆ Core.coreSizes (Core.signed g) := by
  intro u hu
  obtain ⟨U, hU, hc⟩ := in_core_iff.mp hu
  let f : Equiv.Perm (ClauseIndex m) := (Equiv.refl _).prodCongr (σ.prodCongr σ)
  apply in_core_iff.mpr
  refine ⟨U.image f, (card_image_of_injective U f.injective).trans hU, ?_⟩
  intro c x
  obtain ⟨⟨p, a, b⟩, ht, ha, hb, hbad⟩ := hc c (σ.symm ∘ x)
  refine ⟨f (p, a, b), mem_image_of_mem _ ht, ?_, ?_, ?_⟩
  · exact σ.symm_apply_eq.mp ha
  · exact σ.symm_apply_eq.mp hb
  · exact hbad.imp (congrArg σ) (fun hh => (he a b) ▸ hh)

theorem relabel : RelabelGoal := by
  intro m g h σ hs
  have he (u v) : edge h u v = edge g (σ u) (σ v) := by
    rw [Bool.eq_iff_iff, ← simple_adj, hs]
    rfl
  refine Set.Subset.antisymm (core_transport σ he) (core_transport σ.symm ?_)
  intro u v
  rw [he, σ.apply_symm_apply, σ.apply_symm_apply]

end Ramsey.ReserveJanson
