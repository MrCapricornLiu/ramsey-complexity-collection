module
public import Ramsey.Redundant.Private
public import Ramsey.Critical.Star

/-! # Forcing the core span and excluding short tests on the zero guard slice -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {σ I : Type} [Fintype I] {B : I → Row σ} {Q : Row σ}
    {Y Z : Finset (Func σ)}

def rows [Fintype σ] (B : I → Row σ) := univ.image (failure ∘ B)

theorem rows_eq [Fintype σ] (B : I → Row σ) : (↑(rows B) : Set (Func σ)) = Core.inputs B := by
  unfold rows
  rw [coe_image,coe_univ,Set.image_univ]
  rfl

theorem UniqueCore.forced (hu : UniqueCore B Q)
    (hy : (↑Y : Set _) ⊆ Core.inputs (more B Q)) (hz : Tests Z (span K (↑Y : Set _))) :
    Core.inputs B ⊆ (↑Y : Set _) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,hq,hx⟩ := hu.outside i
  obtain ⟨f,hf,hf'⟩ := covered hz x
  obtain ⟨(_|j),rfl⟩ := hy hf
  · exact False.elim (hf' hq)
  rw [← hx j hf']
  exact hf

theorem UniqueCore.rank [Fintype σ] (hu : UniqueCore B Q) :
    Fintype.card I ≤ finrank K (span K (Core.inputs B)) := by
  let Y := rows B
  have he : (↑Y : Set _) = Core.inputs B := rows_eq _
  have hz : Tests Y (span K (↑Y : Set _)) := by
    refine ⟨fun _ hf => subset_span hf,fun x => ?_⟩
    obtain ⟨i,hi⟩ := hu.covers x
    exact ⟨failure (B i),he.symm.subset (show failure (B i) ∈ Core.inputs B from ⟨i,rfl⟩),hi⟩
  rw [← he]
  exact rank_lower hu.least.1 he.subset hz

variable {n : ℕ}

def cube (v : Fin n → K) : Point (Var n) := pt false false (Star.bits v)

theorem linear {f : Func (Var n)} (hf : f ∈ span K (Core.inputs (base n))) :
    ∃ L : (Fin n → K) →ₗ[K] K, ∀ v ≠ 0, f (cube v) = L v := by
  refine Submodule.span_induction (p:=fun t _ =>
    ∃ L : (Fin n → K) →ₗ[K] K, ∀ v ≠ 0, t (cube v) = L v) ?_
      ⟨0,fun _ _ => rfl⟩ ?_ ?_ hf
  · rintro _ ⟨((i|i)|((_ | _)|p)),rfl⟩
    · refine ⟨LinearMap.proj i,fun v _ => ?_⟩
      change P i (cube v) = v i
      apply (show ∀ a b : K, (a ≠ 0 ↔ b ≠ 0) → a = b by decide)
      simp [P_iff,cube,Star.bits]
    · exact ⟨0,fun v _ => not_ne_iff.mp (mt (R_iff i (cube v)).mp (by simp [cube]))⟩
    · exact ⟨0,fun v _ => not_ne_iff.mp (mt (D_iff (cube v)).mp (by simp [cube]))⟩
    · refine ⟨0,fun v hv => ?_⟩
      change T n (cube v) = 0
      by_contra hn
      apply hv
      funext j
      simpa [cube,Star.bits] using (T_iff _).mp hn j
    exact ⟨0,fun v _ => not_ne_iff.mp (mt (E_iff p (cube v)).mp (by simp [cube]))⟩
  · rintro f g _ _ ⟨L,hL⟩ ⟨M,hM⟩
    exact ⟨L+M,fun v hv => by simp [hL v hv,hM v hv]⟩
  · rintro a f _ ⟨L,hL⟩
    exact ⟨a • L,fun v hv => by simp [hL v hv]⟩

theorem many {Z : Finset (Func (Var n))}
    (hz : Tests Z (span K (Core.inputs (base n)))) : n ≤ Z.card := by
  choose L hL using fun f : Z => linear (hz.1 f.val f.property)
  let P₀ := LinearMap.pi L
  have hi : Function.Injective P₀ := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    obtain ⟨f,hf,hx⟩ := hz.2 (cube v)
    exact hx ((hL ⟨f,hf⟩ v hn).trans (congrFun hv ⟨f,hf⟩))
  have hc := Fintype.card_le_of_injective _ hi
  have e : (2:ℕ)^n ≤ 2^Z.card := by simpa [K,ZMod.card,Fintype.card_fun] using hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e

end Ramsey.Redundant
