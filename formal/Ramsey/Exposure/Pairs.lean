module
public import Ramsey.Exposure.Nullity

/-! # A square rank-loss bound on the total mass of pairs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n h : ℕ} {A : Site n}

theorem nu_single (v : Fin n → Addr h) (x : Fin n) (hx : v x ≠ 0) :
    nullity v {x} = 0 := by
  rw [nullity,card_singleton,Finset.coe_singleton,Set.image_singleton,finrank_span_singleton hx]

theorem nu_pair (v : Fin n → Addr h) (hv : ∀ i, v i ≠ 0) (x y : Fin n) (hxy : x ≠ y) :
    nullity v {x,y} = if v x = v y then 1 else 0 := by
  rw [nu_insert _ (show x ∉ ({y} : Site n) by simp [hxy]),nu_single _ _ (hv y),zero_add]
  unfold stall plane
  rw [coe_singleton,Set.image_singleton]
  have e : v x ∈ K ∙ v y ↔ v x = v y := by
    constructor
    · intro h
      obtain ⟨a,ha⟩ := mem_span_singleton.mp h
      have hn : a ≠ 0 := by
        intro h₀
        rw [h₀,zero_smul] at ha
        exact hv _ ha.symm
      rw [bit_one hn,one_smul] at ha
      exact ha.symm
    intro ex
    rw [ex]
    exact mem_span_singleton_self _
  simp only [e]

theorem repeats (v : Fin n → Addr h) (hv : ∀ i, v i ≠ 0) (x : Fin n) (A : Site n) :
    (A.filter fun y => v x = v y).card ≤ nullity v A + 1 := by
  let F := A.filter fun y => v x = v y
  have hs : plane v F ≤ K ∙ v x := by
    apply span_mono
    rintro _ ⟨y,hy,rfl⟩
    exact (mem_filter.mp hy).2.symm
  have hr := finrank_mono hs
  rw [finrank_span_singleton (hv x)] at hr
  have := nu_rank v F
  have := nu_mono v (show F ⊆ A from filter_subset _ _)
  change F.card ≤ _
  omega

theorem nu_pairs (v : Fin n → Addr h) (hv : ∀ i, v i ≠ 0) (A : Site n) :
    ∑ e ∈ pairs A, nullity v e ≤ (nullity v A)^2 := by
  induction A using Finset.induction_on with
  | empty =>
    rw [pairs,powersetCard_eq_empty.mpr (by simp),sum_empty]
    exact Nat.zero_le _
  | insert x A hx ih =>
    have dis : Disjoint (pairs A) ((A.powersetCard 1).image (insert x)) := by
      apply disjoint_left.mpr
      intro e he ha
      obtain ⟨q,_,rfl⟩ := mem_image.mp ha
      exact hx ((mem_powersetCard.mp he).1 (mem_insert_self _ _))
    have bound : ∑ e ∈ (A.powersetCard 1).image (insert x), nullity v e ≤
        (A.filter fun y => v x = v y).card := by
      apply (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans
      rw [powersetCard_one,sum_map]
      rw [← Nat.cast_id (A.filter fun y => v x = v y).card,← sum_boole]
      apply le_of_eq
      apply sum_congr rfl
      intro y hy
      exact nu_pair v hv x y (fun e => hx (e.symm ▸ hy))
    rw [show pairs (insert x A) = pairs A ∪ (A.powersetCard 1).image (insert x) from
      powersetCard_succ_insert hx 1,sum_union dis,nu_insert v hx]
    by_cases hs : v x ∈ plane v A
    · rw [stall,ite_eq_left hs]
      have h := repeats v hv x A
      nlinarith
    rw [stall,ite_eq_right hs,add_zero]
    have he : (A.filter fun y => v x = v y) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨ha,e⟩ := mem_filter.mp hy
      exact hs (e.symm ▸ plane_mem v ha)
    rw [he,card_empty] at bound
    exact (Nat.add_le_add ih bound).trans (by simp)

theorem pairs_mass (x : Labels (Fin n) t r) (hr : regular x A) :
    ∑ e ∈ pairs A, g x e ≤ 256*r*t := by
  unfold g
  rw [sum_comm]
  apply le_trans _ hr
  apply sum_le_sum
  intro l _
  have hu (i : Fin n) : row x l i ≠ 0 := by
    intro h
    have he : dotProduct (row x l i) (col x l i) = 1 := Cell.diag _
    simp [h] at he
  have hw (i : Fin n) : col x l i ≠ 0 := by
    intro h
    have he : dotProduct (row x l i) (col x l i) = 1 := Cell.diag _
    simp [h] at he
  rw [sum_add_distrib]
  exact Nat.add_le_add (nu_pairs _ hu _) (nu_pairs _ hw _)

end Ramsey.Exposure
