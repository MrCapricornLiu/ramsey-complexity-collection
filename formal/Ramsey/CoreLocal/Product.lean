module
public import Ramsey.CoreLocal.Goal

/-! # Independent coordinate laws and exact resampling identities -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V]

structure ProductLaw (p : I → V → ℝ) : Prop where
  mass : ∀ i, (∑ v, p i v) = 1
  nonneg : ∀ i v, 0 ≤ p i v

variable {p : I → V → ℝ}

omit [Fintype I] in
theorem productLaw_of_dist {k : ℝ} (h : ∀ i, Dist (p i) k) : ProductLaw p :=
  ⟨fun i => (h i).mass, fun i => (h i).nonneg⟩

theorem ProductLaw.pos (hp : ProductLaw p) (z : I → V) : 0 ≤ density p z :=
  prod_nonneg fun i _ => hp.nonneg i _

theorem ProductLaw.total (hp : ProductLaw p) : ∑ z, density p z = 1 := by
  unfold density
  rw [← Fintype.prod_sum]
  simp [hp.mass]

theorem ProductLaw.const (hp : ProductLaw p) (a : ℝ) :
    independent p (fun _ => a) = a := by
  unfold independent
  rw [← sum_mul, hp.total, one_mul]

theorem ProductLaw.nonnegative (hp : ProductLaw p) {f : (I → V) → ℝ}
    (h : ∀ z, 0 ≤ f z) : 0 ≤ independent p f :=
  sum_nonneg fun z _ => mul_nonneg (hp.pos z) (h z)

theorem ProductLaw.mono (hp : ProductLaw p) {f g : (I → V) → ℝ}
    (h : ∀ z, f z ≤ g z) : independent p f ≤ independent p g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (hp.pos z)

theorem ProductLaw.mean (hp : ProductLaw p) {f : (I → V) → ℝ} {a : ℝ}
    (h : ∀ z, f z ≤ a) : independent p f ≤ a :=
  (hp.mono (g := fun _ => a) h).trans_eq (hp.const a)

theorem ProductLaw.abs (hp : ProductLaw p) (f : (I → V) → ℝ) :
    |independent p f| ≤ independent p (fun z => |f z|) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun z _ => by rw [abs_mul, abs_of_nonneg (hp.pos z)]

theorem independent_add (p : I → V → ℝ) (f g : (I → V) → ℝ) :
    independent p (fun z => f z + g z) = independent p f + independent p g := by
  simp only [independent, mul_add, sum_add_distrib]

theorem independent_sub (p : I → V → ℝ) (f g : (I → V) → ℝ) :
    independent p (fun z => f z - g z) = independent p f - independent p g := by
  simp only [independent, mul_sub, sum_sub_distrib]

theorem independent_mul (p : I → V → ℝ) (c : ℝ) (f : (I → V) → ℝ) :
    independent p (fun z => c * f z) = c * independent p f := by
  unfold independent
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem independent_sum (p : I → V → ℝ) (q : V → ℝ) (f : V → (I → V) → ℝ) :
    independent p (fun z => ∑ v, q v * f v z) = ∑ v, q v * independent p (f v) := by
  unfold independent
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Swap the ith coordinate with an auxiliary symbol. The outside entries
of p need not be normalized, or even nonnegative. -/
theorem replace_coordinate (p : I → V → ℝ) (i : I) (h : (∑ v, p i v) = 1)
    (q : V → ℝ) (f : (I → V) → ℝ) :
    independent (Function.update p i q) f =
      ∑ v, q v * independent p (fun z => f (Function.update z i v)) := by
  let flip := fun t : V × (I → V) => (t.2 i, Function.update t.2 i t.1)
  have hf : Function.Involutive flip := by
    rintro ⟨v, z⟩
    simp [flip]
  have hd (v : V) (z : I → V) :
      p i v * density (Function.update p i q) z =
        q (z i) * density p (Function.update z i v) := by
    unfold density
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => p j _) (mem_univ i)]
    rw [Function.update_self, Function.update_self, mul_left_comm]
    congr 2
    exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  let old := fun t : V × (I → V) => p i t.1 * (density (Function.update p i q) t.2 * f t.2)
  let new := fun t : V × (I → V) => q t.1 * (density p t.2 * f (Function.update t.2 i t.1))
  have he : (∑ t, old t) = ∑ t, new t := by
    refine Fintype.sum_bijective flip hf.bijective old new ?_
    rintro ⟨v, z⟩
    simp only [old, new, flip, Function.update_idem, Function.update_eq_self, ← mul_assoc, hd]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [old, new, ← mul_sum] at he
  rw [← sum_mul, h, one_mul] at he
  exact he

theorem resample (p : I → V → ℝ) (i : I) (h : (∑ v, p i v) = 1) (f : (I → V) → ℝ) :
    independent p f = ∑ v, p i v * independent p (fun z => f (Function.update z i v)) := by
  rw [← replace_coordinate p i h (p i), Function.update_eq_self]

theorem resample_inside (p : I → V → ℝ) (i : I) (h : (∑ v, p i v) = 1) (f : (I → V) → ℝ) :
    independent p f = independent p (fun z => ∑ v, p i v * f (Function.update z i v)) := by
  rw [resample p i h f]
  exact (independent_sum p (p i) (fun v z => f (Function.update z i v))).symm

end Ramsey.CoreLocal
