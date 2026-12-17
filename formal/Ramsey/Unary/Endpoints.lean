module
public import Ramsey.Unary.EndpointGoal

/-! # Exact vertex satisfiability and the ceiling on a charged layer -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

open Pairs

theorem vertex_iff : VertexGoal := by
  intro V F _ _ l _ R k
  constructor
  · rintro ⟨x,hx,hs,hc⟩
    let B := univ.filter (fun v => x v ≠ 0)
    have hc' : complete R B := by
      intro i hi j hj hij
      by_contra hn
      exact (mul_ne_zero (mem_filter.mp hi).2 (mem_filter.mp hj).2) (hc _ _ hij hn)
    have h₁ (i) : x i = if i ∈ B then 1 else 0 := by
      have h := hx i
      rw [sq,← mul_sub_one] at h
      rcases mul_eq_zero.mp h with he|he
      · simp [B,he]
      rw [sub_eq_zero] at he
      simp [B,he]
    have h₂ : (B.card:F) = k := by
      simp_rw [h₁] at hs
      rwa [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,
        sub_eq_zero] at hs
    have h₃ : k % l ≤ B.card := by
      rcases le_total k B.card with h|h
      · exact (Nat.mod_le k l).trans h
      have hm : B.card ≡ k [MOD l] := by
        rw [Nat.modEq_iff_dvd' h, ← CharP.cast_eq_zero_iff F l]
        rw [Nat.cast_sub h,h₂,sub_self]
      exact hm.symm.le.trans (Nat.mod_le B.card l)
    obtain ⟨A,hA,he⟩ := exists_subset_card_eq h₃
    exact ⟨A,fun i hi j hj => hc' i (hA hi) j (hA hj),he⟩
  rintro ⟨B,hb,hc⟩
  refine ⟨fun v => if v ∈ B then 1 else 0,?_,?_,?_⟩
  · intro v
    by_cases hv : v ∈ B <;> simp [hv]
  · have hv : ((k%l:ℕ):F) + (l:F) * (↑(k/l:ℕ) : F) = k := by
      simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (Nat.cast : ℕ → F) (Nat.mod_add_div k l)
    rw [CharP.cast_eq_zero F l,zero_mul,add_zero] at hv
    rwa [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,hc,sub_eq_zero]
  intro u v huv hn
  by_cases hu : u ∈ B
  · have hv : v ∉ B := fun hv => hn (hb u hu v hv huv)
    simp [hv]
  simp [hu]

lemma valid_complete {ι V : Type} {R : V → V → Prop} {A : ι → V → Prop} {e : (ι × V) →₀ ℕ}
    (h : valid R A e) : complete R (vset e) := by
  obtain ⟨x,hx,he⟩ := h
  intro i hi j hj hij
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  rw [← he u hu,← he v hv]
  exact hx.2 _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)
    (fun he' => hij ((he u hu).symm.trans ((congrArg x he').trans (he v hv))))

theorem ceiling : CeilingGoal := by
  intro V F _ _ _ R b k n q der A h
  obtain ⟨_,_,e,_,hvalid,_,hq,rfl⟩ := (der.mem_charged _).mp h
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hq⟩,valid_complete hvalid⟩

end Ramsey.Unary
