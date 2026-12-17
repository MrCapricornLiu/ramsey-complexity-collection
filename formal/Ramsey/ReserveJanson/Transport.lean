module
public import Ramsey.ReserveJanson.StabilityGoal

/-! # Transporting the four graph properties under relabelling -/

@[expose] public section
noncomputable section
open Finset Function BinaryRamsey
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} {k q m : ℕ}

def relabelled (σ : Equiv.Perm V) (R : Forbidden k V) : Forbidden k V :=
  fun i j u v => R i j (σ.symm u) (σ.symm v)

theorem relabelled_cover (σ : Equiv.Perm V) {R : Forbidden k V} (hc : Covers R) :
    Covers (relabelled σ R) := by
  intro x hx
  exact hc (σ.symm ∘ x) (σ.symm.injective.comp hx)

theorem relabelled_colour {σ : Equiv.Perm V} {R : Forbidden k V} {c : Bool}
    {E H : V → V → Bool} (he : ∀ u v, H u v = E (σ u) (σ v)) (ho : Opposite H c R) :
    Opposite E c (relabelled σ R) := by
  intro i j hij u v huv hr
  have h := ho i j hij _ _ (σ.symm.injective.ne huv) hr
  rwa [he,σ.apply_symm_apply,σ.apply_symm_apply] at h

theorem relabelled_volume [Fintype V] (σ : Equiv.Perm V) (R : Forbidden k V) :
    volume (relabelled σ R) = volume R := by
  unfold volume
  apply sum_congr rfl
  intro p _
  apply Fintype.sum_equiv (σ.symm.prodCongr σ.symm)
  rintro ⟨u,v⟩
  simp [relabelled]

theorem relabelled_blocked (σ : Equiv.Perm V) (R : Forbidden k V)
    (e : Fin k → Fin q → V) :
    blocked (relabelled σ R) (fun i u => σ (e i u)) = blocked R e := by
  funext i j u v
  simp [blocked, relabelled]

structure Conditions (m : ℕ) (a b δ : ℝ) (g : RG m) : Prop where
  lower : ¬ Thin m δ (edge g)
  upper : ¬ RamseyBad (Fin (2*m)) g
  localize : Localized m a b (edge g)
  balance : Balanced a (edge g)

theorem Conditions.reindex {a b δ : ℝ} {g h : RG m} {σ : Equiv.Perm (Vertex m)}
    (d : Conditions m a b δ g) (hs : simple h = BinaryRamsey.reindex σ (simple g)) :
    Conditions m a b δ h := by
  have he (u v) : edge h u v = edge g (σ u) (σ v) := by
    rw [Bool.eq_iff_iff, ← simple_adj, hs]
    rfl
  constructor
  · rintro ⟨c,R,ho,hc,hv⟩
    exact d.lower ⟨c, relabelled σ R, relabelled_colour he ho, relabelled_cover σ hc,
      (relabelled_volume σ R).le.trans hv⟩
  · rintro ⟨x,c,hx,hc⟩
    exact d.upper ⟨σ ∘ x,c,σ.injective.comp hx,fun i j hij =>
      (he (x i) (x j)).symm.trans (hc i j hij)⟩
  · intro c R e ho hc hi hv
    have ht : Injective (uncurry (fun i u => σ (e i u))) := σ.injective.comp hi
    have hv' : bucketCost (relabelled σ R) (fun i u => σ (e i u)) ≤ (1+b) * (m : ℝ)^2 := by
      unfold bucketCost
      rw [relabelled_blocked]
      exact hv
    have hz := d.localize c _ _ (relabelled_colour he ho) (relabelled_cover σ hc) ht hv'
    unfold bucketRates at hz
    rw [relabelled_blocked] at hz
    exact hz
  · intro c
    apply le_trans _ (d.balance c)
    apply le_of_eq
    apply Fintype.sum_equiv (σ.prodCongr σ)
    rintro ⟨u,v⟩
    simp [he]

end Ramsey.ReserveJanson
