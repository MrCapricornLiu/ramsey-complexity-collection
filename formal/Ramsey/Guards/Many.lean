module
public import Ramsey.Guards.Goal

/-! # Interpolation on a full basis gives different maximum cliques -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical
namespace Ramsey.Guards

theorem Device.unique {h q : ℕ} (D : Device h q)
    {A B : Fin q → Addr h} {S : Finset (Space h)}
    (hS : S.card = h) (hc : D.G.IsClique ↑S)
    (ha : ∀ i ∈ S, ∀ j : Fin q, D.z i j = dotProduct (A j) (D.u i))
    (hb : ∀ i ∈ S, ∀ j : Fin q, D.z i j = dotProduct (B j) (D.u i)) :
    A = B := by
  have ht := (D.basis S hc).span_eq_top_of_card_eq_finrank' (by
    simp [Addr, hS])
  funext j
  apply dotProduct_eq
  intro x
  have hx : x ∈ span (ZMod 2) (Set.range fun i : S => D.u i) := by
    rw [ht]
    exact mem_top
  refine Submodule.span_induction
    (p := fun x _ => dotProduct (A j) x = dotProduct (B j) x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact (ha i i.property j).symm.trans (hb i i.property j)
  · simp
  · intro x y _ _ h₁ h₂
    rw [dotProduct_add, dotProduct_add, h₁, h₂]
  · intro a x _ h₁
    rw [dotProduct_smul, dotProduct_smul, h₁]

theorem many_of_guard (hg : GuardGoal) : ManyGoal := by
  filter_upwards [hg] with h hh
  obtain ⟨D⟩ := hh (h/8) le_rfl
  refine ⟨D.G, D.indep, fun S hc => ?_, ?_⟩
  · simpa [Addr, finrank_pi] using (D.basis S hc).fintype_card_le_finrank
  let T := univ.filter fun S : Finset (Space h) => S.card = h ∧ D.G.IsClique ↑S
  choose S hs hc hz using D.realize
  let f : (Fin (h/8) → Addr h) → T := fun A =>
    ⟨S A, mem_filter.mpr ⟨mem_univ _, hs A, hc A⟩⟩
  have hf : Injective f := by
    intro A B e
    have eq : S A = S B := congrArg Subtype.val e
    exact D.unique (hs A) (hc A) (hz A) (eq.symm ▸ hz B)
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hle
  simpa [Addr, Fintype.card_fun, ZMod.card, pow_mul] using hle

end Ramsey.Guards
