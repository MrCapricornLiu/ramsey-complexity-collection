module
public import Ramsey.Capacity.Moments

/-! # A simultaneous realization of four moment bounds -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

namespace Moments
variable {α β γ Ω : Type} [Fintype Ω] {H : ℕ}

def mass (T : Finset γ) (u : γ → α) (ω : α → Bool) : ℤ := ∑ i ∈ T, sign (u i) ω

def corr [DecidableEq α] (T : Finset γ) (u v : γ → α) (ω : α → Bool) : ℤ :=
  ∑ i ∈ T, bond (u i) (v i) ω

theorem realize [Nonempty Ω] (w r t : ℤ) (hw : 0 < w) (hr : 0 < r)
    (A B C D : Ω → ℤ)
    (ha : ∑ ω, (A ω)^2 ≤ w*t*Fintype.card Ω)
    (hb : ∑ ω, (B ω)^2 ≤ r*t*Fintype.card Ω)
    (hc : ∑ ω, (C ω)^2 ≤ r*t*Fintype.card Ω)
    (hd : ∑ ω, (D ω)^2 ≤ r*(2*t)*Fintype.card Ω) :
    ∃ ω, (A ω)^2 ≤ 5*w*t ∧ (B ω)^2 ≤ 5*r*t ∧ (C ω)^2 ≤ 5*r*t ∧ (D ω)^2 ≤ 5*r*t := by
  let score (ω : Ω) := r*(A ω)^2 + w*(B ω)^2 + w*(C ω)^2 + w*(D ω)^2
  have h : ∑ ω, score ω ≤ ∑ _ω : Ω, 5*w*r*t := by
    unfold score
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
      ← mul_sum,sum_const,nsmul_eq_mul,card_univ]
    apply le_trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hr.le)
      (mul_le_mul_of_nonneg_left hb hw.le)) (mul_le_mul_of_nonneg_left hc hw.le))
      (mul_le_mul_of_nonneg_left hd hw.le))
    exact le_of_eq (by ring)
  obtain ⟨ω,_,hω⟩ := exists_le_of_sum_le univ_nonempty h
  unfold score at hω
  have ha' := mul_nonneg hr.le (sq_nonneg (A ω))
  have hb' := mul_nonneg hw.le (sq_nonneg (B ω))
  have hc' := mul_nonneg hw.le (sq_nonneg (C ω))
  have hd' := mul_nonneg hw.le (sq_nonneg (D ω))
  have he : 5*w*r*t = r*(5*w*t) := by ring
  have hf : r*(5*w*t) = w*(5*r*t) := by ring
  rw [he] at hω
  refine ⟨ω,le_of_mul_le_mul_left (by omega) hr,?_⟩
  rw [hf] at hω
  exact ⟨le_of_mul_le_mul_left (by omega) hw,le_of_mul_le_mul_left (by omega) hw,
    le_of_mul_le_mul_left (by omega) hw⟩

theorem choose [Fintype α] [DecidableEq α] (T : Finset γ) (J : Finset β) (t : γ → α)
    (u v : β → α) (hw : 0 < T.card) (hr : 0 < J.card) (ht : Thin T t H)
    (hu : Thin J u H) (hv : Thin J v H) :
    ∃ ω, (mass T t ω)^2 ≤ 5*(T.card:ℤ)*H ∧
      (mass J u ω)^2 ≤ 5*(J.card:ℤ)*H ∧ (mass J v ω)^2 ≤ 5*(J.card:ℤ)*H ∧
      (corr J u v ω)^2 ≤ 5*(J.card:ℤ)*H := by
  apply realize T.card J.card H (by positivity) (by positivity)
  · exact sign_moment T t ht
  · exact sign_moment J u hu
  · exact sign_moment J v hv
  simpa only [corr,Nat.cast_mul,Nat.cast_ofNat] using bond_moment J u v hu hv
end Moments

end Ramsey.Capacity
