module
public import Ramsey.CoreLocal.Step
public import Ramsey.CoreFlow.Support

/-! # Iteration over a branching sequence of partial draws -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V] {W : Table I V} {P p : I → V → ℝ}
  {T S : Finset I} {x : I → V} {i : I} {k A η D : ℝ} {f w : (I → V) → ℝ}

theorem growth_ge (n : ℕ) (ha : 1 ≤ A) : 1 ≤ growth n A := one_le_pow₀ ha

theorem growth_succ (n : ℕ) (A : ℝ) : growth (n+1) A = growth n A * A^4 := by
  simp only [growth, Nat.mul_add, Nat.mul_one, pow_add]

theorem observe_mix (p : V → ℝ) (s : Finset V) (w : V → (I → V) → ℝ) (f : (I → V) → ℝ) :
    observe (mix p s w) f = ∑ y ∈ s, p y * observe (w y) f := by
  simp only [observe, mix, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

theorem observe_point (x : I → V) (f : (I → V) → ℝ) : observe (point x) f = f x := by
  unfold observe
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · simp [point, flag]
  · exact fun z _ h => by simp [point, flag, h]

private theorem accrue {r : V → ℝ} (hr : Dist r k) (ha : 1 ≤ A) (n : ℕ)
    (s : Finset V) {cost obs : V → ℝ} {value ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ y ∈ s, obs y ≤ growth n A * (cost y + 4096*n*ε))
    (hs : (∑ y ∈ s, r y * cost y) ≤ A^4 * (value + 4096*ε)) :
    (∑ y ∈ s, r y * obs y) ≤ growth (n+1) A * (value + 4096*(↑(n+1:ℕ):ℝ)*ε) := by
  have hn : 0 ≤ growth n A := zero_le_one.trans (growth_ge n ha)
  have hm : (∑ y ∈ s, r y) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hr.nonneg y)).trans_eq hr.mass
  have ha' : (∑ y ∈ s, r y) ≤ A^4 := hm.trans (one_le_pow₀ ha)
  calc
    _ ≤ ∑ y ∈ s, r y * (growth n A * (cost y + 4096*n*ε)) :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (hr.nonneg y)
    _ = growth n A * ((∑ y ∈ s, r y * cost y) + (∑ y ∈ s, r y) * (4096*n*ε)) := by
      rw [sum_mul, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ growth n A * (A^4 * (value + 4096*ε) + A^4 * (4096*n*ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add hs (mul_le_mul_of_nonneg_right ha' (by positivity))) hn
    _ = _ := by rw [growth_succ, Nat.cast_add, Nat.cast_one]; ring

private theorem children (hP : ProductLaw P) (hW : CoreFlow.Matrix W)
    (ha : 1 ≤ A) (hc : CutAll W k η D) (he : 0 ≤ η+D*k)
    (ht : T.card ≤ 4) (hf : ∀ z, 0 ≤ f z) (hf' : ∀ z, f z ≤ 1)
    (hi : i ∈ S) (hp : ∀ j ∈ S, Dist (p j) k)
    (s : Finset V) (q : V → I → V → ℝ) (w : V → (I → V) → ℝ)
    (dom : ∀ y ∈ s, ∀ j ∈ S.erase i, ∀ v, q y j v ≤ A*(p j v * W j i v y))
    (tail : ∀ y ∈ s, Flow W k A (S.erase i) (Function.update x i y) (q y) (w y)) :
    (∑ y ∈ s, p i y * potential W P T f (T ∩ S.erase i) (Function.update x i y) (q y)) ≤
      A^4 * (potential W P T f (T ∩ S) x p + 4096 * (η+D*k)) := by
  let U := T ∩ S
  have hu : U.card ≤ 4 := (card_le_card inter_subset_left).trans ht
  have hpu : ∀ j ∈ U, Dist (p j) k := fun j hj => hp j (mem_inter.mp hj).2
  have hu' : U.erase i ⊆ S.erase i := erase_subset_erase _ inter_subset_right
  have he' : i ∈ T ↔ i ∈ U := by simp [U, hi]
  have hn := sum_extension (x := x) hP hW hpu (hp _ hi) he' hu hc he hf hf'
  rw [inter_erase]
  calc
    _ ≤ ∑ y ∈ s, p i y * (A^4 * extension W P T f U x p i y) := by
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ ((hp i hi).nonneg y)
      exact potential_dominated hP hW hpu (fun j hj => (tail _ hy).atom j (hu' hj))
        hu ha hf y (fun j hj => dom _ hy j (hu' hj))
    _ = A^4 * ∑ y ∈ s, p i y * extension W P T f U x p i y := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hn) (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg ((hp _ hi).nonneg y) (extension_nonneg hW hP hpu hf i y)

/-- The reference law keeps only the unexposed part of the fixed test.
The normalization loss is paid for at most four coordinates per step. -/
theorem iterate (hP : ProductLaw P) (hW : CoreFlow.Matrix W)
    (ha : 1 ≤ A) (hc : CutAll W k η D) (he : 0 ≤ η+D*k)
    (ht : T.card ≤ 4) (hl : On T f) (hf : ∀ z, 0 ≤ f z) (hf' : ∀ z, f z ≤ 1)
    (flow : Flow W k A S x p w) :
    observe w f ≤ growth S.card A *
      (potential W P T f (T ∩ S) x p + 4096 * S.card * (η + D*k)) := by
  induction flow with
  | done x p =>
    simp [observe_point, growth, terminal W hP hl]
  | @step S x p i hi hp s q w dom tail ih =>
    rw [observe_mix]
    have hcard := card_erase_add_one hi
    rw [← hcard]
    exact accrue (hp _ hi) ha (S.erase i).card s he ih (children hP hW ha hc he ht hf hf'
      hi hp s q w dom tail)

theorem marginal : MarginalGoal := by
  intro I V _ _ W k A η D x p w hW hk ha hη hD hc hflow T ht f hl hf hf'
  have hp := productLaw_of_dist (fun i => hflow.atom i (mem_univ i))
  have hh := iterate hp hW ha hc (by positivity) ht hl hf hf' hflow
  simpa only [card_univ, inter_univ, potential, stage_start] using hh

end Ramsey.CoreLocal
