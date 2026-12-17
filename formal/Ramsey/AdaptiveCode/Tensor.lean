module
public import Ramsey.AdaptiveCode.TensorGoal

/-! # Weighted rank of a grid filtration

A tensor outside the low box has a row of degree greater than d*w.
Replacing that row by one saves at least d*w degrees. Point indicators
restore the deleted factor using one linear image per row and point.
-/

@[expose] public section
noncomputable section
open Module Finset Function
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode
namespace Tensor

variable {ι X F : Type} [Field F]

section Rank
variable {Y κ : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

/-- If I misses the box, the intersection of R with I uses only
dimensions contributed by the additional subspace H. -/
theorem loss {R I B H : Submodule F Y} (hI : Disjoint I B) (hr : R ≤ B ⊔ H) :
    finrank F ↥(R ⊓ I) ≤ finrank F H := by
  have hd : Disjoint B (R ⊓ I) := hI.symm.mono_right inf_le_right
  have h : B ⊔ (R ⊓ I) ≤ B ⊔ H := sup_le le_sup_left (inf_le_left.trans hr)
  have he := Submodule.finrank_sup_add_finrank_inf_eq B (R ⊓ I)
  rw [hd.eq_bot,finrank_bot,add_zero] at he
  have hm := (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank B H)
  rw [he] at hm
  exact Nat.le_of_add_le_add_left hm

private theorem rank_sum [Fintype κ] (T : κ → Submodule F Y) (n : ℕ)
    (h : ∀ i, finrank F (T i) ≤ n) : finrank F ↥(⨆ i, T i) ≤ Fintype.card κ * n := by
  have aux (s : Finset κ) : finrank F ↥(⨆ i ∈ s, T i) ≤ s.card * n := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.iSup_insert,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add (h i) ih)
  have htop : (⨆ i, T i) ≤ (⨆ i ∈ univ, T i) :=
    iSup_le fun i => le_iSup₂_of_le i (mem_univ i) le_rfl
  exact (Submodule.finrank_mono htop).trans (aux univ)

end Rank

/-- The image under one point indicator in one row. -/
def piece (R : Submodule F (Arr ι X F)) (p : ι × X) : Submodule F (Arr ι X F) :=
  R.map (gate p.1 (fun x => if x = p.2 then 1 else 0))

variable [Fintype ι] [DecidableEq ι] {A : ι → Filtration F X}
  {U : Submodule F (X → F)} {I : Submodule F (Arr ι X F)} {d w j : ℕ}

theorem tensor_box {g : ι → X → F} (hg : ∀ i, g i ∈ U) :
    tensor g ∈ boxSpace U ∅ := by
  refine mem_box.mpr fun i _ a => ?_
  let c := ∏ k ∈ univ.erase i, g k (a k)
  convert U.smul_mem c (hg i) using 1
  ext x
  change (∏ k, g k (update a i x k)) = c * g i x
  rw [← mul_prod_erase _ _ (mem_univ i),update_self,mul_comm]
  congr 1
  exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]

theorem low_grid (hU : ∀ i, (A i).V (d*w) ≤ U) (hj : j ≤ d) :
    gridLevel A (j*w) ≤ boxSpace U ∅ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,g,ha,hg,rfl⟩
  apply tensor_box
  intro i
  have h : a i ≤ ∑ k, a k := single_le_sum (fun k _ => Nat.zero_le (a k)) (mem_univ i)
  exact hU i ((A i).mono (h.trans (ha.trans (Nat.mul_le_mul_right w hj))) (hg i))

/-- Drop one high row and use the degree-zero constant in its place. -/
theorem drop_row {a : ι → ℕ} {g : ι → X → F} {i : ι}
    (ha : (∑ k, a k) ≤ (d+j)*w) (hg : ∀ k, g k ∈ (A k).V (a k)) (hi : d*w < a i) :
    tensor (update g i 1) ∈ gridLevel A (j*w) := by
  refine Submodule.subset_span ⟨update a i 0,update g i 1,?_,?_,rfl⟩
  · rw [← add_sum_erase _ _ (mem_univ i),update_self,zero_add,
      sum_update_of_notMem (notMem_erase i univ)]
    rw [← add_sum_erase _ _ (mem_univ i),Nat.add_mul] at ha
    omega
  · intro k
    by_cases h : k = i
    · subst k
      rw [update_self,update_self]
      exact (A i).one
    · rw [update_of_ne h,update_of_ne h]
      exact hg k

variable [Fintype X]

/-- Expand a single row in point indicators. No independence or basis
condition on any of the row filtrations is used. -/
theorem restore_row (g : ι → X → F) (i : ι) :
    tensor g = ∑ v : X, g i v • gate i (fun x => if x = v then 1 else 0)
      (tensor (update g i 1)) := by
  funext x
  rw [Finset.sum_apply,sum_eq_single_of_mem (x i) (mem_univ _)]
  · rw [Pi.smul_apply,smul_eq_mul,gate_apply,ite_eq_left rfl,one_mul]
    unfold tensor
    rw [← mul_prod_erase _ (fun k => g k (x k)) (mem_univ i),
      ← mul_prod_erase _ (fun k => update g i 1 k (x k)) (mem_univ i),
      update_self,Pi.one_apply,one_mul]
    congr 1
    exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]
  · intro v _ hv
    simp [gate_apply,hv.symm]

theorem split_grid (hU : ∀ i, (A i).V (d*w) ≤ U) (j : ℕ) :
    gridLevel A ((d+j)*w) ≤ boxSpace U ∅ ⊔ ⨆ p, piece (gridLevel A (j*w)) p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,g,ha,hg,rfl⟩
  by_cases h : ∀ i, a i ≤ d*w
  · apply Submodule.mem_sup_left
    exact tensor_box fun i => hU i ((A i).mono (h i) (hg i))
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hdrop := drop_row ha hg hi
    apply Submodule.mem_sup_right
    rw [restore_row g i]
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
    apply Submodule.mem_iSup_of_mem (i,v)
    exact ⟨_,hdrop,rfl⟩

/-- Each lost dimension at level d+j is covered by one of the images
of level j. The images may overlap freely. -/
theorem loss_le (hU : ∀ i, (A i).V (d*w) ≤ U) (hI : Disjoint I (boxSpace U ∅)) (j : ℕ) :
    finrank F ↥(gridLevel A ((d+j)*w) ⊓ I) ≤
      Fintype.card ι * Fintype.card X * finrank F (gridLevel A (j*w)) := by
  refine (loss hI (split_grid hU j)).trans ?_
  rw [← Fintype.card_prod]
  exact rank_sum (piece (gridLevel A (j*w))) _ fun _ => Submodule.finrank_map_le _ _

/-- Extend the nonnegative loss sum by d terms before shifting its index.
This avoids a separate truncation case when t is smaller than d. -/
theorem shift (D E : ℕ → ℕ) (c d t : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (h₀ : ∀ j < d, E j = 0) (h : ∀ j, E (d+j) ≤ c * D j) :
    weight t z (fun j => E j) ≤ (c:ℝ) * z^d * weight t z (fun j => D j) := by
  calc
    _ ≤ weight (d+t) z (fun j => E j) := by
      unfold weight
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun _ _ _ => by positivity)
    _ = ∑ j ∈ range (t+1), z^(d+j) * (E (d+j) : ℝ) := by
      rw [weight,Nat.add_assoc,sum_range_add]
      have he : (∑ j ∈ range d, z^j * (E j : ℝ)) = 0 :=
        sum_eq_zero fun j hj => by simp [h₀ j (mem_range.mp hj)]
      rw [he,zero_add]
    _ ≤ _ := by
      rw [weight,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h' : (E (d+j) : ℝ) ≤ (c:ℝ) * D j := by exact_mod_cast h j
      refine (mul_le_mul_of_nonneg_left h' (pow_nonneg hz _)).trans_eq ?_
      rw [pow_add]
      ring

end Tensor

theorem tensor_bound : TensorGoal := by
  intro ι X F _ _ _ _ A U I d w t z hU hI hz hcap
  let D := fun j => finrank F (gridLevel A (j*w))
  let E := fun j => finrank F ↥(gridLevel A (j*w) ⊓ I)
  have h₀ : ∀ j < d, E j = 0 := by
    intro j hj
    have hd : Disjoint (gridLevel A (j*w)) I := hI.symm.mono_left (Tensor.low_grid hU hj.le)
    unfold E
    rw [hd.eq_bot,finrank_bot]
  have h := Tensor.shift D E _ d t hz h₀ (Tensor.loss_le hU hI)
  rw [Nat.cast_mul] at h
  have hd : 0 ≤ weight t z (fun j => D j) := by
    unfold weight
    exact sum_nonneg fun _ _ => by positivity
  have he := h.trans (mul_le_mul_of_nonneg_right hcap hd)
  have sub : weight t z (fun j => qr (gridLevel A (j*w)) I) =
      weight t z (fun j => D j) - weight t z (fun j => E j) := by
    simp only [weight,qr,D,E,mul_sub,sum_sub_distrib]
  rw [sub]
  change weight t z (fun j => D j) / 2 ≤ _
  linarith

end Ramsey.AdaptiveCode
