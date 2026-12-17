module
public import Ramsey.Unary.ActualGoal
public import Ramsey.Unary.Deleted

/-! # Read off charges from an actual finite derivation -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

open MvPolynomial ProofList

namespace ProofList.Lines

variable {σ V F : Type} {n : ℕ} [Field F] {I : MvPolynomial σ F → Prop}
  (pr : Lines I n) (ok : (σ →₀ ℕ) → Prop) (names : (σ →₀ ℕ) → Finset V) (q : ℕ)

theorem bounds : (pr.charges ok names q).card ≤ pr.used.card ∧ pr.used.card ≤ pr.size := by
  constructor
  · exact card_image_le.trans (card_filter_le ..)
  · exact card_biUnion_le.trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

theorem realize (P : MvPolynomial σ F → Prop)
    (ha : ∀ {p}, I p → P p)
    (hl : ∀ {p t} (a b : F), P p → P t → P (a • p + b • t))
    (hm : ∀ {p} (z : σ), P p →
      (∀ e ∈ p.support, ok e → (names e).card = q → names e ∈ pr.charges ok names q) →
      P (X z * p)) : P 1 := by
  obtain ⟨i,hi⟩ := pr.root
  rw [← hi]
  clear hi
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    cases hs : pr.steps i with
    | ax h => exact ha h
    | linear j k hj hk a b he =>
      rw [he]
      exact hl a b (ih j hj) (ih k hk)
    | times j hj z he =>
      rw [he]
      refine hm z (ih j hj) fun e he' ho hq => ?_
      have hj' : j ∈ pr.operands := mem_biUnion.mpr ⟨i,mem_univ _,by simp [hs,Step.src]⟩
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj',he'⟩,ho,hq⟩,rfl⟩

end ProofList.Lines

theorem actual_list : ActualListGoal := by
  intro ι V F _ _ R A n q pr
  exact ⟨pr.realize (valid R A) vset q _ Proves.input Proves.linear Proves.times,
    pr.bounds (valid R A) vset q⟩

theorem actual_vertex : ActualVertexGoal := by
  intro V F _ _ R k n q pr
  let ok := fun e : V →₀ ℕ => ∀ u ∈ e.support, ∀ v ∈ e.support, u ≠ v → R u v
  refine ⟨pr.realize ok (fun e => e.support) q _ ?_ CountProves.linear CountProves.times,
    pr.bounds ok (fun e => e.support) q⟩
  intro p hp
  cases hp with
  | bool v => exact .boolean v
  | count => exact .count
  | conflict h hn => exact .forbidden h hn

private lemma split_diff {V : Type} {A : Finset V} {X Y : Finset (Finset V)}
    (ha : A ∈ X \ Y) : A ∈ X ∧ A ∉ Y := mem_sdiff.mp ha

open Pairs in
theorem actual_edit : ActualEditGoal := by
  intro V F _ _ _ _ R H E k n q h pr sym hE hdel hq hh
  have hp := pr.proves (fun _ _ => True) hq (by simp)
  let Q := cliques R h
  let keep := Q.filter (complete H)
  have hk : keep ⊆ Q := filter_subset _ _
  apply double_cover keep hk
  · intro A ha
    obtain ⟨ha,hA⟩ := mem_filter.mp ha
    exact meets sym hq hh hp A (mem_filter.mpr ⟨(mem_filter.mp ha).1,hA⟩)
  · intro A ha
    have hs : A ∈ Q ∧ A ∉ keep := split_diff ha
    obtain ⟨hm,hn⟩ := hs
    have hr := (mem_filter.mp hm).2
    have ht : ¬ complete H A := fun ht => hn (mem_filter.mpr ⟨hm,ht⟩)
    unfold complete at ht
    push Not at ht
    obtain ⟨u,hu,v,hv,hne,hbad⟩ := ht
    have hmem := hdel _ _ (hr _ hu _ hv hne) hbad
    exact ⟨_,hmem,hE _ hmem,insert_subset hu (singleton_subset_iff.mpr hv)⟩

end Ramsey.Unary
