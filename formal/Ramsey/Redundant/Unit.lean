module
public import Ramsey.Redundant.Restrict

/-! # One redundant unit leaves the optimal cost unchanged -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {σ I : Type} [Fintype I] {B : I → Row σ} {z : σ} {b : Bool}

theorem UniqueCore.omit (h : UniqueCore B {(z,b)}) (i : I) (c : Bool) : (z,c) ∉ B i := by
  have priv (j : I) : ∃ x, x z = b ∧ failure (B j) x ≠ 0 ∧ ∀ k, failure (B k) x ≠ 0 → k = j := by
    obtain ⟨x,hx,hk⟩ := h.outside j
    have he : x z = b := by
      by_contra hn
      exact (failure_iff _ _).mpr (by simpa using hn) hx
    obtain ⟨k,hf⟩ := h.covers x
    exact ⟨x,he,hk k hf ▸ hf,hk⟩
  have absent (j : I) : (z,b) ∉ B j := by
    obtain ⟨x,hx,hj,_⟩ := priv j
    exact fun hl => (failure_iff _ _).mp hj _ hl hx
  obtain ⟨x,hx,_,hi⟩ := priv i
  let y := Function.update x z c
  obtain ⟨j,hj⟩ := h.covers y
  have hv : failure (B j) x ≠ 0 := by
    apply (failure_iff _ _).mpr
    rintro ⟨a,d⟩ hl
    by_cases he : a = z
    · subst a
      exact fun he' => absent j (show (z,b) ∈ B j from (hx.symm.trans he') ▸ hl)
    simpa [y,he] using (failure_iff _ _).mp hj _ hl
  rw [← hi j hv]
  exact fun hl => (failure_iff _ _).mp hj _ hl (by simp [y])

theorem unit_cost : UnitGoal := by
  intro σ I _ _ B C h hc w t ht
  obtain ⟨⟨z,b⟩,rfl⟩ := card_eq_one.mp hc
  obtain ⟨_,π,rfl⟩ := ht
  let u : Point σ → Point σ := fun x => Function.update x z b
  apply translate (E:=Core.inputs B) u _ _ π
  · intro a
    by_cases e : a = z
    · subst a
      cases b
      · rw [show pull u (Parity.coord z) = 0 by ext x; simp [pull,u,Parity.coord]]
        exact zero_mem _
      · rw [show pull u (Parity.coord z) = 1 by ext x; simp [pull,u,Parity.coord]]
        exact Parity.one_V _ _
    rw [show pull u (Parity.coord a) = Parity.coord a by ext x; simp [pull,u,Parity.coord,e]]
    exact Parity.coord_V a
  rintro _ ⟨(_|i),rfl⟩
  · left
    change pull u (failure {(z,b)}) = 0
    funext x
    exact by_contra fun hn => (failure_iff _ (u x)).mp hn (z,b) (mem_singleton_self _) (by simp [u])
  right
  refine ⟨i,?_⟩
  change failure (B i) = pull u (failure (B i))
  funext x
  apply (show ∀ p q : K, (p ≠ 0 ↔ q ≠ 0) → p = q by decide)
  change failure (B i) x ≠ 0 ↔ failure (B i) (u x) ≠ 0
  rw [failure_iff,failure_iff]
  apply forall_congr'
  rintro ⟨a,c⟩
  apply forall_congr'
  intro hl
  have e : a ≠ z := by rintro rfl; exact h.omit i c hl
  simp [u,e]

end Ramsey.Redundant
