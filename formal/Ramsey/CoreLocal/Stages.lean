module
public import Ramsey.CoreLocal.Product
public import Ramsey.CoreLocal.Pairs

/-! # Product reference law over unexposed coordinates of the test -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} {P p q : I → V → ℝ} {T U : Finset I} {x : I → V} {i : I}
  {W : Table I V} {k A : ℝ} {f : (I → V) → ℝ}

/-- U consists of the coordinates in T still to be sampled. Coordinates outside
T keep their original distributions throughout, as f does not inspect them. -/
def stage (P : I → V → ℝ) (T U : Finset I) (x : I → V) (p : I → V → ℝ)
    (j : I) (v : V) : ℝ :=
  if j ∈ U then p j v else if j ∈ T then flag (v = x j) else P j v

theorem stage_start (P : I → V → ℝ) (T : Finset I) (x : I → V) : stage P T T x P = P := by
  funext j v
  by_cases h : j ∈ T <;> simp [stage, h]

theorem stage_dist [Fintype V] (hP : ProductLaw P) (hp : ∀ j ∈ U, Dist (p j) k)
    (T : Finset I) (x : I → V) : ProductLaw (stage P T U x p) := by
  constructor
  · intro j
    by_cases hj : j ∈ U
    · simpa only [stage, ite_eq_left hj] using (hp j hj).mass
    by_cases ht : j ∈ T
    · simp [stage, hj, ht, flag]
    · simpa only [stage, ite_eq_right hj, ite_eq_right ht] using hP.mass j
  · intro j v
    by_cases hj : j ∈ U
    · simpa only [stage, ite_eq_left hj] using (hp j hj).nonneg v
    by_cases ht : j ∈ T
    · simp only [stage, ite_eq_right hj, ite_eq_left ht, flag]
      split <;> norm_num
    · simpa only [stage, ite_eq_right hj, ite_eq_right ht] using hP.nonneg j v

theorem stage_inside (ht : i ∈ T) (y : V) :
    stage P T (U.erase i) (Function.update x i y) p =
      Function.update (stage P T U x p) i (fun v => flag (v = y)) := by
  funext j v
  by_cases h : j = i
  · subst j
    simp [stage, ht]
  · simp [stage, h]

theorem stage_outside (hi : i ∉ U) (ht : i ∉ T) (y : V) :
    stage P T (U.erase i) (Function.update x i y) p = stage P T U x p := by
  rw [erase_eq_of_notMem hi]
  funext j v
  by_cases h : j = i
  · subst j
    simp [stage, ht, hi]
  · simp [stage, h]

variable [Fintype I] [Fintype V]

def potential (W : Table I V) (P : I → V → ℝ) (T : Finset I) (f : (I → V) → ℝ)
    (U : Finset I) (x : I → V) (p : I → V → ℝ) : ℝ :=
  independent (stage P T U x p) (fun z => pairs W U z * f z)

theorem terminal (W : Table I V) (hP : ProductLaw P) (hf : On T f)
    (x : I → V) (p : I → V → ℝ) :
    potential W P T f ∅ x p = f x := by
  have hp : ∀ j ∈ (∅ : Finset I), Dist (p j) 0 := by simp
  have hstage := stage_dist hP hp T x
  unfold potential
  refine Eq.trans ?_ (hstage.const (f x))
  refine sum_congr rfl fun z _ => ?_
  by_cases h : ∀ i ∈ T, z i = x i
  · simp only [pairs_empty, one_mul, hf _ _ h]
  push Not at h
  obtain ⟨j, hj, hj'⟩ := h
  have he : density (stage P T ∅ x p) z = 0 := by
    unfold density
    exact prod_eq_zero (mem_univ j) (by simp [stage, hj, flag, hj'])
  rw [he, zero_mul, zero_mul]

def extension (W : Table I V) (P : I → V → ℝ) (T : Finset I) (f : (I → V) → ℝ)
    (U : Finset I) (x : I → V) (p : I → V → ℝ) (i : I) (y : V) : ℝ :=
  independent (stage P T (U.erase i) (Function.update x i y) p)
    (fun z => star W (U.erase i) i z y * (pairs W (U.erase i) z * f z))

theorem extension_nonneg (hW : CoreFlow.Matrix W) (hP : ProductLaw P)
    (hp : ∀ j ∈ U, Dist (p j) k) (hf : ∀ z, 0 ≤ f z) (i : I) (y : V) :
    0 ≤ extension W P T f U x p i y := by
  have hp' (j : I) (hj : j ∈ U.erase i) := hp j (mem_of_mem_erase hj)
  exact (stage_dist hP hp' T _).nonnegative fun z =>
    mul_nonneg (star_nonneg hW _ _ _ _) (mul_nonneg (pairs_nonneg hW _ _) (hf z))

theorem extension_inside (hW : CoreFlow.Matrix W)
    (hi : i ∈ U) (ht : i ∈ T) (hp : Dist (p i) k) (y : V) :
    extension W P T f U x p i y =
      independent (stage P T U x p) (fun z =>
        pairs W U (Function.update z i y) * f (Function.update z i y)) := by
  have hm : (∑ v, stage P T U x p i v) = 1 := by simpa [stage, hi] using hp.mass
  rw [extension, stage_inside ht, replace_coordinate _ i hm]
  rw [sum_eq_single_of_mem y (mem_univ y)]
  · simp only [flag, ↓reduceIte, one_mul]
    refine sum_congr rfl fun z _ => congrArg (_ * ·) ?_
    have he := pairs_insert hW.symm (notMem_erase i U) (Function.update z i y)
    rw [insert_erase hi, pairs_fixed (notMem_erase i U), Function.update_self,
      star_fixed (notMem_erase i U)] at he
    simp only [he, pairs_fixed (notMem_erase i U), star_fixed (notMem_erase i U)]
    ring
  · exact fun v _ h => by simp [flag, h]

end Ramsey.CoreLocal
