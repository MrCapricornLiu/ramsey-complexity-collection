module
public import Ramsey.Transversal.OrderGoal

/-! # Integer shifts with small expected strict incoming weight

Summing the induced budgets over integer superlevel sets bounds the
energy from above. A shift vector within twice the allowed tolerance
of the supremum gives all the required one-coordinate inequalities.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped BigOperators Classical
namespace Ramsey.Transversal.OrderProof

variable {I : Type} [Fintype I] {b : I → I → ℝ} {β : ℝ}

private theorem layers {a N : ℕ} (ha : a ≤ N) :
    (∑ h ∈ range N, if h < a then (1:ℝ) else 0) = a := by
  have he : (range N).filter (· < a) = range a := by
    ext h
    simp only [mem_filter,mem_range]
    omega
  rw [sum_boole,he,card_range]

/-- Count each orientation, including the factor two in Budget. -/
theorem level_bound (hb : Budget b β) (A : I → ℕ) :
    (∑ i, ∑ j, b i j * (min (A i) (A j) : ℕ)) ≤ 2*β * ∑ i, (A i:ℝ) := by
  let N := ∑ i, A i
  have ha (i : I) : A i ≤ N :=
    single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hpair (i j : I) :
      (∑ h ∈ range N, if h < A i then (if h < A j then b i j else 0) else 0) =
        b i j * (min (A i) (A j) : ℕ) := by
    rw [← layers ((min_le_left (A i) (A j)).trans (ha i)),mul_sum]
    refine sum_congr rfl fun h _ => ?_
    by_cases hi : h < A i <;> by_cases hj : h < A j <;> simp [lt_min_iff,hi,hj]
  have step (h : ℕ) :
      (∑ i, ∑ j, if h < A i then (if h < A j then b i j else 0) else 0) ≤
        2*β * ∑ i, if h < A i then (1:ℝ) else 0 := by
    simpa only [sum_filter,sum_ite_irrel,sum_const_zero,sum_boole] using
      hb (univ.filter fun i => h < A i)
  have h := sum_le_sum (s := range N) (fun h _ => step h)
  rw [← sum_comm_cycle,← mul_sum,sum_comm (s := range N)] at h
  simp_rw [hpair,fun i => layers (ha i)] at h
  exact h

/-- Probability that the other priority is strictly higher. -/
def strict (H a c : ℕ) : ℝ :=
  𝔼 u : Fin H, 𝔼 v : Fin H, if a + u.val < c + v.val then (1:ℝ) else 0

private def pair (H a c : ℕ) : ℝ :=
  𝔼 u : Fin H, 𝔼 v : Fin H, ((min (a+u.val) (c+v.val) : ℕ):ℝ)

private theorem pair_comm (H a c : ℕ) : pair H a c = pair H c a := by
  unfold pair
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by rw [min_comm]

private theorem pair_step (H a c : ℕ) : pair H (a+1) c = pair H a c + strict H a c := by
  unfold pair strict
  rw [← expect_add_distrib]
  refine expect_congr rfl fun u _ => ?_
  rw [← expect_add_distrib]
  refine expect_congr rfl fun v _ => ?_
  by_cases h : a + u.val < c + v.val
  · rw [ite_eq_left h,show min (a+1+u.val) (c+v.val) = min (a+u.val) (c+v.val)+1 by omega]
    simp
  · rw [ite_eq_right h,show min (a+1+u.val) (c+v.val) = min (a+u.val) (c+v.val) by omega,add_zero]

private def energy (b : I → I → ℝ) (β : ℝ) (H : ℕ) (A : I → ℕ) : ℝ :=
  (∑ i, ∑ j, b i j * pair H (A i) (A j)) - 2*β * ∑ i, (A i:ℝ)

private theorem bounded (hb : Budget b β) (hn : ∀ i j, 0 ≤ b i j)
    (H : ℕ) [NeZero H] : BddAbove (Set.range (energy b β H)) := by
  refine ⟨∑ i, ∑ j, b i j * H, ?_⟩
  rintro _ ⟨A,rfl⟩
  have hpair (i j : I) :
      b i j * pair H (A i) (A j) ≤ b i j * (min (A i) (A j) : ℕ) + b i j * H := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hn i j)
    refine expect_le univ_nonempty fun u _ => expect_le univ_nonempty fun v _ => ?_
    exact_mod_cast (show min (A i + u.val) (A j + v.val) ≤ min (A i) (A j) + H by omega)
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hpair i j
  simp_rw [sum_add_distrib] at h
  unfold energy
  linarith only [h,level_bound hb A]

private theorem energy_raise (hdiag : ∀ i, b i i = 0) (hsymm : ∀ i j, b i j = b j i)
    (β : ℝ) (H : ℕ) (A : I → ℕ) (i : I) :
    energy b β H (update A i (A i + 1)) = energy b β H A +
      2 * ((∑ j, b i j * strict H (A i) (A j)) - β) := by
  let A' := update A i (A i + 1)
  let D := fun j => b i j * strict H (A i) (A j)
  have first (j k : I) :
      b j k * pair H (A' j) (A' k) = b j k * pair H (A j) (A k) +
        (if j = i then D k else 0) + (if k = i then D j else 0) := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        simp [D,hdiag]
      · simp [A',hk,pair_step,D,mul_add]
    · by_cases hk : k = i
      · subst k
        simp only [A',update_of_ne hj,update_self,ite_eq_right hj,ite_true,add_zero]
        rw [pair_comm H (A j) (A i+1),pair_step,pair_comm H (A i) (A j),mul_add,hsymm j i]
      · simp [A',hj,hk]
  have second (j : I) : (A' j:ℝ) = (A j:ℝ) + if j = i then 1 else 0 := by
    by_cases h : j = i <;> simp [A',h]
  have row : (∑ j, ∑ k, if j = i then D k else 0) = ∑ k, D k := by
    rw [sum_comm]
    simp
  change energy b β H A' = _
  unfold energy
  simp_rw [first,second,sum_add_distrib]
  rw [row]
  simp [D]
  ring

/-- No attainment theorem is needed for the unbounded integer lattice. -/
theorem shifts (hdiag : ∀ i, b i i = 0) (hsymm : ∀ i j, b i j = b j i)
    (hn : ∀ i j, 0 ≤ b i j) (hb : Budget b β) (H : ℕ) [NeZero H]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : I → ℕ, ∀ i, (∑ j, b i j * strict H (A i) (A j)) ≤ β + δ := by
  let S := Set.range (energy b β H)
  have hs : S.Nonempty := ⟨_,0,rfl⟩
  obtain ⟨_,⟨A,rfl⟩,hA⟩ :=
    exists_lt_of_lt_csSup hs (sub_lt_self (sSup S) (show 0 < 2*δ by positivity))
  refine ⟨A,fun i => ?_⟩
  have h : energy b β H (update A i (A i+1)) ≤ sSup S :=
    le_csSup (bounded hb hn H) (Set.mem_range_self _)
  rw [energy_raise hdiag hsymm] at h
  linarith only [h,hA]

end Ramsey.Transversal.OrderProof
