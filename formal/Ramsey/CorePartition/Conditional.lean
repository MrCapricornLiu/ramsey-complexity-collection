module
public import Ramsey.CorePartition.Calculus
public import Ramsey.CorePartition.GraphGoal

/-! # Conditioning on the colour of an independent representative -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V C : Type} [Fintype V] {p : I → V → ℝ}

theorem in_fibre (c : I × V → C) (i : I) (v : V) (t : C) :
    v ∈ fibre c i t ↔ c (i,v) = t := by simp [fibre]

theorem volume_nonneg (hp : ProductLaw p) (c : I × V → C) (i : I) (t : C) :
    0 ≤ volume p c i t := sum_nonneg fun _ _ => hp.nonneg _ _

theorem within_nonneg (hp : ProductLaw p) (c : I × V → C) (i : I) (t : C) (v : V) :
    0 ≤ within p c i t v := by
  unfold within
  split_ifs
  · exact hp.nonneg _ _
  · exact div_nonneg (hp.nonneg _ _) (volume_nonneg hp c _ _)
  exact le_rfl

theorem within_total (hp : ProductLaw p) (c : I × V → C) (i : I) (t : C) :
    ∑ v, within p c i t v = 1 := by
  by_cases h : volume p c i t = 0
  · simp [within,h,hp.mass]
  simp only [within,ite_eq_right h,← sum_filter]
  have he : univ.filter (fun x => x ∈ fibre c i t) = fibre c i t := by ext; simp
  rw [he,← sum_div]
  exact div_self h

theorem selected_law (hp : ProductLaw p) (c : I × V → C) (r : I → V) :
    ProductLaw (selected p c r) :=
  ⟨fun i => within_total hp c i _, fun i v => within_nonneg hp c i _ v⟩

theorem selected_eq {c : I × V → C} {r : I → V}
    (h : ∀ i, 0 < volume p c i (c (i,r i))) :
    selected p c r = restrict p (fun i => fibre c i (c (i,r i))) := by
  funext i v
  rw [selected,within,ite_eq_right (h i).ne']
  rfl

theorem volume_within (hp : ProductLaw p) (c : I × V → C) (i : I) (t : C) (v : V) :
    volume p c i t * within p c i t v = if c (i,v) = t then p i v else 0 := by
  by_cases h : volume p c i t = 0
  · rw [h,zero_mul]
    split_ifs with he
    · exact ((sum_eq_zero_iff_of_nonneg (s:=fibre c i t) (fun u _ => hp.nonneg i u)).mp h
        v ((in_fibre c i v t).mpr he)).symm
    rfl
  simp only [within,ite_eq_right h,in_fibre]
  split_ifs
  · exact mul_div_cancel₀ _ h
  rw [mul_zero]

variable [Fintype C]

theorem rep_average (p : I → V → ℝ) (c : I × V → C) (i : I) (f : C → ℝ) :
    (∑ a, p i a * f (c (i,a))) = ∑ t, volume p c i t * f t := by
  rw [← sum_fiberwise univ (fun a => c (i,a))]
  refine sum_congr rfl fun t _ => ?_
  rw [volume,sum_mul]
  exact sum_congr rfl fun a ha => by rw [(in_fibre c i a t).mp ha]

theorem within_average (hp : ProductLaw p) (c : I × V → C) (i : I) (v : V) :
    (∑ a, p i a * within p c i (c (i,a)) v) = p i v := by
  rw [rep_average p c i (fun t => within p c i t v)]
  simp only [volume_within hp,Fintype.sum_ite_eq]

theorem tiny_average (p : I → V → ℝ) (c : I × V → C) (i : I) {s : ℝ} (hs : 0 < s) :
    (∑ a, p i a * flag (volume p c i (c (i,a)) < s)) ≤ Fintype.card C * s := by
  rw [rep_average p c i (fun t => flag (volume p c i t < s))]
  have h (t : C) : volume p c i t * flag (volume p c i t < s) ≤ s := by
    by_cases ht : volume p c i t < s
    · simpa [flag,ht] using ht.le
    simpa [flag,ht] using hs.le
  simpa using (sum_le_sum (s:=univ) (fun t _ => h t))

variable [Fintype I]

def tiny (p : I → V → ℝ) (c : I × V → C) (s : ℝ) (r : I → V) : ℝ :=
  ∑ i, flag (volume p c i (c (i,r i)) < s)

theorem tiny_mean (hp : ProductLaw p) (c : I × V → C) {s : ℝ} (hs : 0 < s) :
    independent p (tiny p c s) ≤ Fintype.card I * Fintype.card C * s := by
  unfold tiny
  rw [independent_fin]
  have h (i : I) : independent p (fun r => flag (volume p c i (c (i,r i)) < s)) ≤
      Fintype.card C * s := by
    rw [one_coordinate hp i (fun a => flag (volume p c i (c (i,a)) < s))]
    exact tiny_average p c i hs
  simpa [mul_assoc] using sum_le_sum (s:=univ) (fun i _ => h i)

end Ramsey.CorePartition
